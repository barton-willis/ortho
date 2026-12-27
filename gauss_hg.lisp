#|

Algorithmic overview

The primary method used is summation of the series DLMF 15.15.E1 using a well-chosen value of z0​. 
When convergence of this series is too slow, the code may instead:

 o apply a connection formula such as DLMF 15.8.E1,
 o dispatch to a special-case evaluation, for example 2F1(a,b;a;x), or ...
 o evaluate an exact symbolic expression numerically using nfloat.

In an effort to reduce rounding errors, the series summation uses Kahan summation. It also accumulates the sum of 
the absolute values of the terms, allowing estimation of the accuracy of the result.

For the cases of 2F1(integer,integer,integer,x), where x lies outside the unit circle, the code uses hgfred 
to find an exact symbolic formula for the hypergeometic function and dispatches nfloat on the symbolic expression.

References:

(a) Hypergeometric Functions, E Norlund, (1955), especially Eq 1-21. https://www.scribd.com/document/959992072/N-E-N%C3%B8rlund-1955-Hypergeometric-Functions

(b) An extension of hypergeometric functions, T W Chaundry, Quart J. Math, Oxford Series 14 (1943), 55-58 
    https://academic.oup.com/qjmath/article-abstract/os-14/1/55/1578280?re 

(c) DLMF http://dlmf.nist.gov/15.15.E1 and http://dlmf.nist.gov/16.10.E2

Recent papers on numerical evaluation of the Gauss hypergeometric function

(a)  https://link.springer.com/article/10.1007/s11075-026-02436-2 

|#

(in-package :maxima)

(declaim (special fpprec $fpprec $max_fpprec *bigfloatone*))

;; An evaluation method returns metadata in a structure, possibly including 
;;   (a) bits, the estimated number of bits in the result that are accurate
;;   (b) terms, the number of terms summed to find the result
;;   (c) method, the method used to find the value
;;   (d) estimated-error, an estimate for the absolute error in the result
;;   (e) notes, miscellaneous 
  (defstruct hg-info
     bits               ; estimated accurate bits
     terms              ; number of terms summed
     method             ; symbol naming method
     estimated-error    ; absolute error estimate
     transformation     ; transformation applied
     notes)             ; list of miscellaneous notes

(defmvar $hg_slack_bits 4
  "Number of bits by which the requested accuracy may be relaxed.")

(defmvar $hg_bits nil
"Estimated number of correct bits in the result of the most recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar $hg_method nil
"Method used in the most recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar $hg_terms nil
"Number of terms summed in recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar $hg_error_estimate nil
 "Estimate of the absolute error in the recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar *max-hg-exponential-rate* 0.75)

(defmfun $classify_number (x)
  (cond
    ((integerp x) '$integer)
    (($ratnump x) '$rational)
    ((typep x 'short-float) '$short_float)
    ((typep x 'single-float) '$single_float)
    ((typep x 'double-float) '$double_float)
    ((typep x 'long-float) '$long_float)
    (($bfloatp x) '$bigfloat)
    (t nil)))

(defun multiplicative-identity (&rest a)
  "Return the appropriate multiplicative identity (1 for rational numbers, 1.0d0 for double-floats, 
   1.0b0 for bigfloats, ...) for the numbers in the list a. If any member of the list a is not a
   complex number, return nil."
  (flet ((local-one (s)
           (cond ((or ($ratnump s) (integerp s)) 1)
                 ((floatp s) (coerce 1 (type-of s)))
                 (($bfloatp s) *bigfloatone*))))
    (if (every #'(lambda (q) (complex-number-p q #'$numberp)) a)
        (let ((ones (mapcan #'(lambda (q)
                                (let ((z (risplit q)))
                                  (list (local-one (car z)) (local-one (cdr z)))))
                            a)))
          (fapply 'mtimes ones))
        nil)))

(defun extended-bigfloat-to (x one)
  (cond (($ratnump one)
          (bigfloat::to ($rationalize x)))
        (t (bigfloat::* (bigfloat::to x) (bigfloat:to one)))))
         
(defmfun $rate (x)
  (maxima::to (bigfloat::exponential-rate (bigfloat::to x))))

(defun fp-integer-p (x)
  (integerp (maxima::$rationalize (maxima::to x))))

(in-package  #:bigfloat)

(defun terminating-before-pole-p (u c)
  (and (maxima::fp-integer-p u)
       (<= u 0)
       (<= (- u) (- c))))

(defun hg-denominator-pole-p (a b c)
  (and (maxima::fp-integer-p c)
       (<= c 0)
       (not (or (terminating-before-pole-p a c)
                (terminating-before-pole-p b c)))))

(in-package :maxima)

(defparameter *gauss-hg-methods*
  '(gauss-hg-undefined-case
    bigfloat::gauss-hg-elementary-case
    bigfloat::hg-gauss-polynomial-case
    bigfloat::f21-numeric 
    bigfloat::hg-connection-reflect
    bigfloat::hg-connection-inverse
    gauss-hg-failure-method)
  "Ordered list of methods used to evaluate the Gauss hypergeometric function 2F1(a,b;c;x).
   Each method is a function of four arguments (a b c x). A method that cannot handle
   the given arguments must return nil as its primary value. A successful method returns a 
   bigfloat numeric primary value together with the estimated precision in bits.

  Each of the four arguments to a method must be bigfloat number, and the result must
  also be a bigfloat number.")

(in-package #:bigfloat)

(defun gauss-hg-dispatch (a b c x)
  "Evaluate 2F1 using the methods in *gauss-hg-methods*."
  (dolist (method maxima::*gauss-hg-methods*)
    (multiple-value-bind (f info)
        (handler-case
            (funcall method a b c x)

          (floating-point-overflow ()
             (maxima::bind-fpprec maxima::fpprec
               (let ((one (bigfloat::to maxima::*bigfloatone*)))
                (funcall method (* one a) (* one b) (* one c) (* one x))))))

      (when f
        (return (values f info))))))

(in-package :maxima)

(defun gauss-hg-requested-bits (a b c x)
  (labels ((floating-precision (z)
             (cond ((floatp z) (float-digits z)) ; respects non double float numbers
                   (($bfloatp z) fpprec)         ; governed by global setting of fpprec, not the stored precision of the individual bigfloat
                   (t 0)))                       ; rationals don't matter when at least one float
           (argument-precision (z)
             (let ((parts (risplit z)))
               (max (floating-precision (car parts))
                    (floating-precision (cdr parts))))))

    (cond ((and (complex-number-p a #'$ratnump)
                (complex-number-p b #'$ratnump)
                (complex-number-p c #'$ratnump)
                (complex-number-p x #'$ratnump))
            '$inf)
          (t
               (max (argument-precision a)
                    (argument-precision b)
                    (argument-precision c)
                    (argument-precision x))))))

(defun gauss-hg-rational (a b c x)
   (let ((maxima::*gauss-hg-methods* 
                  (list 
                    'bigfloat::hg-gauss-polynomial-case
                    'gauss-hg-failure-method)))
                (multiple-value-bind (f info)
                  (bigfloat::gauss-hg-dispatch (bigfloat::to a) (bigfloat::to b) (bigfloat::to c) (bigfloat::to x))
                  (setq 
                     $hg_bits '$inf
                     $hg_method (hg-info-method info)
                     $hg_terms (hg-info-terms info)
                     $hg_error_estimate 0)
                  (maxima::to f))))            
           
(defmfun $gauss_hg (a b c x)
  (when (not (and (complex-number-p a #'$numberp)
                  (complex-number-p b #'$numberp)
                  (complex-number-p c #'$numberp)
                  (complex-number-p x #'$numberp)))
    (merror (intl:gettext "Every argument to gauss_hg must be a number; found ~M, ~M, ~M, ~M~%") a b c x))

   ;; clear out old values of hg_bits & friends
   (setq $hg_bits nil
         $hg_method nil
         $hg_terms nil
         $hg_error_estimate nil)
  
  (let* ((requested-bits (gauss-hg-requested-bits a b c x)))

    (cond ((eq requested-bits '$inf)
           (gauss-hg-rational a b c x))
           
          (t
       

    (labels
        ((try-precision (prec)

           (when (> prec (digits-to-bits $max_fpprec))
             (merror (intl:gettext "gauss_hg exceeded max_fpprec while attempting adaptive evaluation")))

           (bind-fpprec (bits-to-digits prec)

             ;; Re-coerce at the current working precision.
             (let* ((one (if (<= prec requested-bits)
                                (multiplicative-identity a b c x)
                                 maxima::*bigfloatone*))
                    (aa (extended-bigfloat-to a one))
                    (bb (extended-bigfloat-to b one))
                    (cc (extended-bigfloat-to c one))
                    (xx (extended-bigfloat-to x one)))

               (multiple-value-bind (f info)
                   (bigfloat::gauss-hg-dispatch aa bb cc xx)

                 (let ((bits   (if info (hg-info-bits info) 0))
                       (method (and info (hg-info-method info)))
                       (err    (and info (maxima::to (hg-info-estimated-error info))))
                       (n      (and info (hg-info-terms info))))

                   (if (and f
                            (or (eq bits 'maxima::$inf) (>= bits (- requested-bits maxima::$hg_slack_bits))))

                       ;; Success
                       (progn
                         (setq $hg_bits bits)
                         (setq $hg_method method)
                         (setq $hg_terms n)
                         (setq $hg_error_estimate err)
                         ;; Round back to the user's requested precision.
                         (bind-fpprec
                             (maxima::bits-to-digits requested-bits)
                             (maxima::to f)))
                       ;; Retry at higher precision.
                       (progn
                         (try-precision
                          (max (* 2 prec) (+ requested-bits 32)))))))))))

      (try-precision requested-bits))))))




(defun gauss-hg-failure-method (a b c x)
  "Signal an error indicating that no gauss_hg evaluation method was able to handle the arguments."
  (setq $hg_bits 0)
  (setq $hg_method 'failure)
  (maxima::merror (intl:gettext  "No gauss_hg method could numerically evaluate 2F1(~M,~M;~M;~M).") a b c x))

(defun bits-to-digits (bits)
  "Convert a precision in bits to the corresponding number of decimal digits."
  (floor (* bits #.(log 2 10))))

(defun digits-to-bits (digits)
  "Convert a precision in decimal digits to the corresponding number of bits."
  (ceiling (* digits #.(log 10 2))))

(defun gauss-hg-undefined-case (a b c x)
  "Detect undefined cases of the Gauss hypergeometric function Signal an error when
   (a) 'c' is a negative integer and it is not a polynomial case
   (b) 'x=1' & realpart(c-a-b) < 0 unless either 'a' or 'b' is a negative integer.
   Otherwise return nil allowing the dispatcher to try another evaluation method."

  (let ((aa (maxima::to a))
        (bb (maxima::to b))
        (cc (maxima::to c))
        (xx (maxima::to x)))

 (when (bigfloat::hg-denominator-pole-p a b c)
    (merror
    (intl:gettext "gauss_hg(~M,~M,~M,~M) is undefined because ~M is a non positive integer.") aa bb cc xx cc))

  (when (and (onep x)
             (not (and (integerp aa) (<= aa 0)))
             (not (and (integerp bb) (<= bb 0)))
             (<= (realpart (- c a b)) 0))
     (maxima::merror "gauss_hg: singular or divergent at x = 1."))

  (values nil 
       (make-hg-info 
        :bits 0
        :method '$undefined_hg))))

(in-package #:bigfloat)

(defparameter *hg-debug* t)

(defmacro hg-debug (fmt &rest args)
  `(when *hg-debug*
     (maxima::mtell ,fmt ,@args)))

(defmethod epsilon ((x cl:rational))
  0)

(defmethod epsilon ((x cl:complex))
  (epsilon (cl:realpart x)))

(defun bf-expt-safe (x y)
  "Compute X^Y, retrying with bigfloats on floating-point overflow."
  (handler-case
      (expt x y)
    (floating-point-overflow ()
      (expt (bigfloat:to x)
            (bigfloat:to y)))))

;; When z is a Maxima rational, this returns the bits in a binary64. Maybe that could be reconsidered.
(defun bits-in-number (z)
  (let* ((x (maxima::to (realpart z))))
      (cond ((maxima::$bfloatp x) (car (last (car x))))
            (t (float-digits x)))))

(defun bits-to-error (bits f)
  (* (expt 2 (- bits)) (map-abs-onto-complex f)))

(defun not-negative-integer-p (x)
  (not (and (integerp x) (<= x 0))))


;; check for special cases. I could special case 2f1(1,1,2,x) = -log(1-x)/x, but I'd need something like
;; nfloat to evaluate -log(1-x)/x (when x is near zero). So let's not do that.
(defun gauss-hg-elementary-case (a b c x)
  (let ((bits (bits-in-number x))
        (f
          (cond
            ((zerop x) 1)

            ((or (zerop a) (zerop b)) 1)

            ((and (= a c) (/= x 1)) (expt (- 1 x) (- b))) ; https://dlmf.nist.gov/15.4#E6

            ((and (= b c) (/= x 1)) (expt (- 1 x) (- a))) ; https://dlmf.nist.gov/15.4#E6

            ;; Gauss theorem (http://dlmf.nist.gov/15.4.E20) & Chu-Vandermonde (https://dlmf.nist.gov/15.4#E24)
            ((and (= x 1) 
                  (not-negative-integer-p c)
                  (not-negative-integer-p (- c a b))
                  (or (> (realpart (- c a b)) 0)
                              (and (integerp a) (<= a 0))
                              (and (integerp b) (<= b 0))))
               (gamma-quotient c (- c a b) (- c a) (- c b)))

            ;; Kummer theorem (https://dlmf.nist.gov/15.4#E26)
            ((and (= x -1) (= c (+ 1 a (- b))))
             (gamma-quotient
              (+ 1 a (- b))
              (+ 1 (/ a 2))
              (+ 1 a)
              (+ 1 (/ a 2) (- b))))

            ((and (= x -1) (= c (+ 1 b (- a))))
              (gamma-quotient
                (+ 1 b (- a))
                (+ 1 (/ b 2))
                (+ 1 b)
                (+ 1 (/ b 2) (- a))))

            (t nil))))

    (values f 
       (maxima::make-hg-info
                           :bits (if f bits 0)
                           :estimated-error (and f (* 8 (epsilon x)))
                           :method 'maxima::$elementary))))

(defun choose-z (x)
  (flet ((rate (z)
           (if (zerop (- z 1))
               1
               (abs (/ z (- z 1))))))

    (cond ((realp x)
           (values (/ x 2) (rate (/ x 2)) t))

          (t 
    (let* ((z (cis (phase (- x 1)))) ; was  ;((z (sqrt (/ (- x 1) (conjugate (- x 1)))))
           (z1 (if (zerop (- 1 z))
                   nil
                   (/ x (- 1 z))))
           (r1 (if z1
                   (rate z1)
                   nil))
           (z2 (if (zerop (+ 1 z))
                   nil
                   (/ x (+ 1 z))))
           (r2 (if z2
                   (rate z2)
                   1)))
      (cond ((and z1 z2)
             (if (< r1 r2)
                 (values z1 r1 nil)
                 (values z2 r2 nil)))
            (z1
             (values z1 r1 nil))
            (t
             (values z2 r2 nil))))))))

#|
Here z is any complex number that allows convergence:

hg([a,b],[c],x) = (1-z)^(-a) * sum(pochhammer(a,k) * hg([-k,b],[c],x/z) * (z/(z-1))^k/k!,k,0,inf));

Define a sequence (hg = hypergeometric)

 hh = k -> hg([-k,b],[c],x/z) * (z/(z-1))^k

A recursion for h is

hh(k+1)*(-((c*z+2*z-b*x-x)/(z-1))-(k*(2*z-x))/(z-1)) +hh(k)*((k*z*(z-x))/(z-1)^2+(z*(z-x))/(z-1)^2)+(k+c+1)*hh(k+2)

 |#

;; Sometimes when all inputs are binary64 numbers (real or complex), evaluating the Chaundy's expansion
;; resuts in an overflow. An example is
;;
;;   gauss_hg(256, 111, 378, 40.480827368716334 + 10.461790637978662*%i)
;;
;; Maybe the code could be fixed up to never needlessly overflow (or underflow) for binary64 numbers--I don't 
;; don't know. Maybe the maximum expo-rate should be decreased to avoid overflow. For now, let's do this:
;; wrap f21-numeric-helper with `ignore-errors`. When an error happens, check if the inputs are binary64 numbers.
;; And if they are, try with f21-numeric with bigfloats.

 (defun algebraic-growth-rate (a b c)
  (max (realpart (+ b (- c) a -1)) (realpart (+ a -1 (- b)))))

(defun use-chaundy-p (rho alg)
  (or (< rho maxima::*max-hg-exponential-rate*) (and (< rho 0.9) (< alg -5))))

(defun f21-numeric (a b c x)
  (let* ((x-pfaff (/ x (- x 1))))
    (multiple-value-bind (z expo-rate real-case)
        (choose-z (bigfloat::to x))

      (let ((z-pfaff (choose-z (bigfloat::to x-pfaff))))

        (let* ((candidates
                 (list
                  ;; Identity
                  (list a b c x z real-case :plain-1)
                  (list b a c x z real-case :plain-2)

                  ;; Pfaff (exponent -b)
                  (list b (- c a) c x-pfaff z-pfaff real-case :pfaff-b-1)
                  (list (- c a) b c x-pfaff z-pfaff real-case :pfaff-b-2)

                  ;; Pfaff (exponent -a)
                  (list a (- c b) c x-pfaff z-pfaff real-case :pfaff-a-1)
                  (list (- c b) a c x-pfaff z-pfaff real-case :pfaff-a-2)

                  ;; Euler
                  (list (- c a) (- c b) c x z real-case :euler-1)
                  (list (- c b) (- c a) c x z real-case :euler-2)))

               (best
                 (car (stable-sort
                       candidates #'<
                       :key (lambda (w)
                              (algebraic-growth-rate
                               (first w) (second w) (third w)))))))

          (destructuring-bind
              (aa bb cc xx zz rr transform)
              best

            ;; Reject the expansion if neither the exponential
            ;; nor the combined exponential/algebraic criterion holds.
            (unless (use-chaundy-p
                     expo-rate
                     (algebraic-growth-rate aa bb cc))
              (return-from f21-numeric
                (values nil
                        (maxima::make-hg-info
                         :bits 0
                         :method 'maxima::$dlmf_15_15_1))))

            (let ((qqq
                    (case transform
                      (:plain-1 1)
                      (:plain-2 1)

                      (:pfaff-b-1 (expt (- 1 x) (- b)))
                      (:pfaff-b-2 (expt (- 1 x) (- b)))

                      (:pfaff-a-1 (expt (- 1 x) (- a)))
                      (:pfaff-a-2 (expt (- 1 x) (- a)))

                      (:euler-1 (expt (- 1 x) (- c (+ a b))))
                      (:euler-2 (expt (- 1 x) (- c (+ a b))))

                      (otherwise
                        (error "Unknown transform ~A" transform)))))

              (multiple-value-bind (f bits nterms)
                  (ignore-errors
                    (f21-numeric-helper aa bb cc xx zz rr))

                (cond
                  (f
                   (values (* qqq f)
                           (maxima::make-hg-info
                            :bits bits
                            :estimated-error
                            (bits-to-error bits (* qqq f))
                            :terms nterms
                            :method 'maxima::$dlmf_15_15_1
                            :transformation transform)))

                  ((and (floatp (realpart x))
                        (< maxima::fpprec maxima::$max_fpprec))
                   (maxima::bind-fpprec
                       (maxima::bits-to-digits (float-digits 1.0))
                     (let ((one (bigfloat::to maxima::*bigfloatone*)))
                       (f21-numeric
                        (* one a) (* one b) (* one c) (* one x)))))

                  (t
                   (values nil
                           (maxima::make-hg-info
                            :method 'maxima::$dlmf_15_15_1
                            :notes 'maxima::$method_failed))))))))))))


(defun map-abs-onto-complex (x)
  (complex (abs (realpart x)) (abs (imagpart x))))

;; Special casing the real case (that is z = x/2) isn't necessary, but doing so reduces
;; the number of arithmetic operations and possibly keeps the rounding error smaller. The
;; special casing increases the testing burden. So be careful to check both cases.

;; Notice: real-case only depends on if x is real--it does not depend on the other
;; arguments a,b, and c being real.

;; Notes about arithmetic ordering:

;;  (a) Let's compute (x-z) phi^2/z as is (no expanding). When z/2 < x < 2 z, the subtraction x-z is done
;;      with no rounding (I think Sterbenz's Lemma)

;;  (b) Similarly we'll keep (2z -x) phi/z factored

;;  (c) Let's compute  ( (c + 2) z - (b + 1) x)) phi / z as it is, but maybe factoring out a z would be better?
;;  
;;  (d) Evaluate ((k+1) w1 h0 + (w3 + k w4) h1)/(k+cp) as is. 

;; Notes about phi

;;  A fundamental solution set (FSS) for the asymptotic solutions to the recurace for 
;;  k -> 2f1(-k,b,c,x/z) phi, where phi = z/(z-1)
;;
;;    {k -> ((z-x)/(z-1))^k k^(b-c), k -> phi k^(-b)}.
;;
;; For convergence, we need |(z-x)/z| < 1 and |phi| < 1, so both members of the FSS decreases exponentially. 
;; That makes the recursion stable.
;; we need the second member to also decrease. This requires that Re(br) > 0. When Re(br) < 0, we need to

;; One last tiny refinement: When x is real, the auxillary parameter z is x/2. For this case, the 
;; recursion simplifes considerable. So we special case z = x/2.

;; Kahan summation: This code uses Kahan summation for the main summation loop. This method does not 
;; convert an ill-conditioned sum into a well conditioned sum. A compiler that doesn't respect associativity 
;; might simplify the  compensation away.

(defun kahan-add (sum compensator term)
  (let* ((y (- term compensator))
         (new-sum (+ sum y))
         (new-compensator (- (- new-sum sum) y)))
    (values new-sum new-compensator y)))

(defun complex-max-norm (z)
"Return max(|real(z)|, |imag(z)|)."
  ;; special case the complex case--possibly it's a bit faster
  (if (complexp z)
      (max (abs (realpart z)) (abs (imagpart z)))
      (abs z)))
      

(defconstant +max-series-iterations+ 1000000
  "Hard safety ceiling to prevent infinite loops in numerical series.")

(defun f21-numeric-helper (a b c x z real-case)
  (let* ((phi (/ z (- z 1)))
         (h0 1)
         (h1  (if real-case  
                 (/ (* (- c (* 2 b)) x) (* c (- x 2)))      ;((c-2*b)*x)/(c*(x-2))
                 (/ (- (* c z) (* b x)) (* c (- z 1)))))    ;(c*z-b*x)/(c*(z-1))
         
         (p1 a)
         ;; initialize the partial sum s to (+ h0 (* p1 h1))) 
         (s (+ h0 (* p1 h1)))
         (c-comp 0)
         (repeat-count 0)
         (sum-abs (+ (map-abs-onto-complex h0) (map-abs-onto-complex (* p1 h1))))
         (macheps (epsilon x))
         (ap1 (+ a 1))
         (cp1 (+ c 1))

         (w1 (if real-case
              (* phi phi)                 ; phi^2
              (/ (* (- x z) phi phi) z))) ; (x-z) phi^2 / z

         ;; no w2 because w2 = w1.
         (w3 (if real-case
             (* (- c (* 2 b)) phi)                          ; (c - 2b) phi
             (/ (- (* (+ c 2) z) (* (+ b 1) x)) (- z 1))))  ; ( c z + 2 z - bx - x) phi / z
         (w4 (if real-case
             0                                  ; 0
             (- (* 2 phi) (/ (* x phi) z))))    ;(2 z - x) phi/z = 2 phi - phi*x/z
         (kk 0)
         (s1 nil)
         (s2 nil)
         (s-inf nil)
         term-val hs)

    (flet ((next-h (k h0 h1) (/ (+ (* (+ k 1) w1 h0) (* (+ w3 (* k w4)) h1)) (+ k cp1)))
           (next-cf (k q) (/ (* q (+ ap1 k)) (+ k 2)))) ; q*(a+k+1)/(k+2)
      ;; --- Main loop ---
      (do ((k 0 (1+ k)))
          ((or (>= repeat-count 3)
               (>= k +max-series-iterations+)))
        (declare (type fixnum k)) 
        (setq kk k)

        ;; Save previous h_k
        (setf hs h1)
        (setf h1 (next-h k h0 h1))
        (setf h0 hs)

        (setf p1 (next-cf k p1))
        (setf term-val (* p1 h1))
        ;; accumulate the sum of the absolute values of the real & imaginary parts
        (setf sum-abs (+ sum-abs (map-abs-onto-complex term-val)))

        ;; save most recent three consecutive values of s
        (psetf s2 s1 
           s1 s)
        ;; Kahan accumulation
        (multiple-value-setq (s c-comp)
           (kahan-add s c-comp term-val))
        ;; Convergence check--maybe this should be more closely tied to the asymptotics?
          (if (< (complex-max-norm term-val) (* macheps macheps (complex-max-norm s)))
             (incf repeat-count)
             (setf repeat-count 0))))

      ;; --- Compute success or failure using the Kahan summation error bound.
      (let* ((cnst (expt (- 1 z) (- a)))
             (error-bound-real (* 2 macheps  (realpart sum-abs))) ; absolute error, not relative error
             (error-bound-imag (* 2 macheps (imagpart sum-abs)))
             (bits (min 
                     (correct-bits error-bound-real (realpart s))
                     (correct-bits error-bound-imag (imagpart s)))))

        ;; Ensure we didn't bail out purely due to hitting the safety ceiling. Should never happen.
        (when (>= kk +max-series-iterations+)
              (return-from f21-numeric-helper (values nil 0 nil)))

        ;; Experiment: this is the theoretical extrapolated limit of the sum.
        ;; I'm not entirely sure this is a good thing to do, but let's try 
        ;; returning the extrapolated sum.
        (when (and s1 s2 s)
          (setq s-inf 

            (+ s
            (if real-case
              (/ (* (- s2 s) x x) (* 4 (- x 1)))
              (/ (+ (- (* s (+ (* z z) (* -2 z) x)))
                 (* s1 (- z 1) (- (* 2 z) x))
                 (- (* s2 z (- z x))))
                 (- x 1))))))

        (let ((bbits (maxima::$round (maxima::to bits))))
            (values (* cnst (or s-inf s)) bbits kk)))))

(defun bf-gamma (x)
  "Evaluate the gamma function at X. If evaluation overflows and X is a double-float, retry using a
   Maxima bigfloat. Otherwise, propagate the original overflow condition. All other errors are 
   propagated without retrying."
  (handler-case
      (bigfloat::to (maxima::ftake 'maxima::%gamma (maxima::to x)))

    (floating-point-overflow (condition)
      (if (typep x 'double-float)
          (bigfloat::to
           (maxima::ftake 'maxima::%gamma
                         (maxima::$bfloat (maxima::to x))))
          (error condition)))))

(defun bf-recp-gamma (x)
  (let ((n (maxima::$rationalize (maxima::to x))))
    (if (and (integerp n) (<= n 0))
      (* 0 x)
      (/ 1 (bf-gamma x)))))

(defun gamma-quotient (a b c d)
  "Compute gamma(a) gamma(b)/(gamma(c) gamma(d)) and classify pole situations.

Returns two values:

  value
    When the quotient can be evaluated return gamma(a) gamma(b)/(gamma(c) gamma(d)) else nil.

  status
      :finite The quotient was evaluated normally.
      :zero At least one denominator gamma factor has a pole and each numerator is finite.
      :exceptional  At least one numerator gamma factor has a pole"

  ;; true iff x isn't in the domain of gamma
  (labels ((gamma-pole-p (x)
           (and (maxima::fp-integer-p x) (<= x 0))))

  (let ((a-pole (gamma-pole-p a))
        (b-pole (gamma-pole-p b))
        (c-pole (gamma-pole-p c))
        (d-pole (gamma-pole-p d)))

    (cond
      ;; denominator pole(s), numerator finite, return 0
      ((and (or c-pole d-pole)
            (not a-pole)
            (not b-pole))
       (values 0 :zero))

      ;; any numerator pole or mixed pole situation
      ((or a-pole
           b-pole)
       (values nil :exceptional))

      ;; When a,b,c,and d are binary64 numbers (real or complex), we run the risk of floating-point
      ;; overflow. To avoid that, we will convert to bigfloats, do the calculation, and convert
      ;; back to binary64. An alternative is to use log_gamma, but I think this gives more rounding 
      ;; error.
      ((and (or (maxima::complex-number-p a #'floatp)
                (maxima::complex-number-p b #'floatp)
                (maxima::complex-number-p c #'floatp)
                (maxima::complex-number-p d #'floatp)))
        (maxima::bind-fpprec maxima::$fpprec
           (let* ((one (bigfloat::to maxima::*bigfloatone*))
                  (aa (* one a))
                  (bb (* one b))
                  (cc (* one c))
                  (dd (* one d))
                  (f (/ (* (bf-gamma aa) (bf-gamma bb)) (* (bf-gamma cc) (bf-gamma dd)))))
            (values f :finite))))

      (t 
       (values (/ (* (bf-gamma a) (bf-gamma b)) (* (bf-gamma c) (bf-gamma d))) :finite))))))

(defun inner-product-with-error-estimate-real-only (a f a-err f-err)
  "Compute the real inner product of A and F, together with
   an absolute error estimate. A-ERR and F-ERR contain
   nonnegative absolute error bounds for their respective inputs."

  (let ((sum 0)
        (compensator 0)
        (err 0)
        (roundoff 0)
        (eps (epsilon (car f))))

    (mapc
     (lambda (ai fi dai dfi)
       (let ((term (* ai fi)))

         ;; Error propagated from the input uncertainties.
         (incf err (+ (* (abs fi) dai)
                      (* (abs ai) dfi)
                      (* dai dfi)))

         ;; Approximate rounding error in multiplication.
         (incf roundoff (* eps (abs term)))

         ;; Accumulate using Kahan compensated summation.
         (multiple-value-bind (new-sum new-compensator y)
             (kahan-add sum compensator term)
           (declare (ignore y))
           (setf sum new-sum
                 compensator new-compensator))

         ;; Approximate rounding error in addition.
         (incf roundoff (* eps (abs sum)))))

     a f a-err f-err)

    (values sum (+ err roundoff))))

(defun inner-product-with-error-estimate (a1 a2 x1 x2 err1 err2)
  "Compute a1*x1 + a2*x2 with componentwise absolute error estimates.
   ERR1 and ERR2 bound the errors in X1 and X2, respectively."

  (let* ((ar1 (realpart a1))
         (ai1 (imagpart a1))
         (ar2 (realpart a2))
         (ai2 (imagpart a2))

         (xr1 (realpart x1))
         (xi1 (imagpart x1))
         (xr2 (realpart x2))
         (xi2 (imagpart x2))

         (er1 (realpart err1))
         (ei1 (imagpart err1))
         (er2 (realpart err2))
         (ei2 (imagpart err2))
         (eps (epsilon xr1))

         (coeff-err
           (list (* 32 eps (abs ar1))
                 (* 32 eps (abs ai1))
                 (* 32 eps (abs ar2))
                 (* 32 eps (abs ai2)))))

    (multiple-value-bind (value-re error-re)
        (inner-product-with-error-estimate-real-only
         (list ar1 (- ai1) ar2 (- ai2))
         (list xr1 xi1 xr2 xi2)
         coeff-err
         (list er1 ei1 er2 ei2))

      (multiple-value-bind (value-im error-im)
          (inner-product-with-error-estimate-real-only
           (list ar1 ai1 ar2 ai2)
           (list xi1 xr1 xi2 xr2)
           coeff-err
           (list ei1 er1 ei2 er2))

        (let* ((value (complex value-re value-im))
               (err (complex error-re error-im))
               (bits-re (correct-bits error-re value-re))
               (bits-im (correct-bits error-im value-im))
               (bits (min bits-re bits-im)))

          (values
           value
           (maxima::make-hg-info
            :bits (maxima::$round (maxima::to bits))
            :estimated-error err
            :method 'maxima::$hg_connection_id)))))))

(in-package :bigfloat)

(defun hg-connection-inverse (a b c x)
  (let* ((z (/ 1 x))
         (coeff1 0)
         (coeff2 0)
         (f1 0)
         (f2 0)
         (err1 0)
         (err2 0))

    (cond ((> (abs z) 1)
           (values
             nil
             (maxima::make-hg-info
               :bits 0)))
    
         ((maxima::fp-integer-p (- a b))
           (hg-integer-a-b-inverse a b c x))

          (t
           (multiple-value-bind (A1 A-status)
               (gamma-quotient c (- b a) b (- c a))

             (multiple-value-bind (B1 B-status)
                 (gamma-quotient c (- a b) a (- c b))

               ;; Logarithmic / exceptional cases.
               (when (or (eq A-status :exceptional)
                         (eq B-status :exceptional))
                 (return-from hg-connection-inverse
                   (values nil (maxima::make-hg-info
                                :bits 0))))

               ;; First contribution.
               (unless (eq A-status :zero)
                 (setf coeff1 (* A1 (expt (- x) (- a))))
                 (multiple-value-bind (ff info)
                     (let ((maxima::*gauss-hg-methods* (list 'bigfloat::f21-numeric 'bigfloat::hg-connection-reflect)))
                           (gauss-hg-dispatch a
                                              (+ a 1 (- c))
                                              (+ a 1 (- b))
                                              z))
                   (setf f1 ff
                         err1 (maxima::hg-info-estimated-error info))))

               ;; Second contribution.
               (unless (eq B-status :zero)
                 (setf coeff2 (* B1 (expt (- x) (- b))))
                 (multiple-value-bind (ff info)
                      (let ((maxima::*gauss-hg-methods* (list 'bigfloat::f21-numeric 'bigfloat::hg-connection-reflect)))
                             (gauss-hg-dispatch b
                                                (+ b 1 (- c))
                                                (+ b 1 (- a))
                                                z))
                   (setf f2 ff
                         err2 (maxima::hg-info-estimated-error info))))

              (cond ((and f1 f2 coeff1 coeff2)
                     (inner-product-with-error-estimate
                       coeff1 coeff2
                       f1 f2
                       err1 err2))
                    (t 
                      (values 
                        nil
                        (maxima::make-hg-info
                          :bits 0
                          :method 'maxima::hg_connection))))))))))

(defun hg-connection-reflect (a b c z)
  (let* ((w (- 1 z))
         (coeff1 0)
         (coeff2 0)
         (f1 0)
         (f2 0)
         (err1 0)
         (err2 0))

    (cond ((> (abs w) 1)
           (values
             nil
             (maxima::make-hg-info
               :bits 0)))
    
         ((maxima::fp-integer-p (- c a b))
           (hg-c-a-b-integer-reflect a b c z))

          (t
           (multiple-value-bind (A1 A-status)
               (gamma-quotient c (- c a b) (- c a) (- c b))

             (multiple-value-bind (B1 B-status)
                 (gamma-quotient c (+ a b (- c)) a b)

               ;; Logarithmic / exceptional cases.
               (when (or (eq A-status :exceptional)
                         (eq B-status :exceptional))
                 (return-from hg-connection-reflect
                   (values nil (maxima::make-hg-info
                                :bits 0))))

               ;; First contribution.
               (unless (eq A-status :zero)
                 (setf coeff1 A1)
                 (multiple-value-bind (ff info)
                    (let ((maxima::*gauss-hg-methods* (list 'bigfloat::f21-numeric 'bigfloat::hg-connection-inverse)))
                       (gauss-hg-dispatch a
                                          b
                                          (+ a b (- c) 1)
                                          w))
                   (setf f1 ff
                         err1 (maxima::hg-info-estimated-error info))))

               ;; Second contribution.
               (unless (eq B-status :zero)
                 (setf coeff2 (* B1 (expt w (- c a b))))
                 (multiple-value-bind (ff info)
                     (let ((maxima::*gauss-hg-methods* (list 'bigfloat::f21-numeric 'bigfloat::hg-connection-inverse)))
                       (gauss-hg-dispatch (- c a)
                                          (- c b)
                                          (+ c (- a) (- b) 1)
                                          w))
                   (setf f2 ff
                         err2 (maxima::hg-info-estimated-error info))))

                (cond ((and f1 f2 coeff1 coeff2)
                     (inner-product-with-error-estimate
                       coeff1 coeff2
                       f1 f2
                       err1 err2))
                    (t 
                      (values 
                        nil
                        (maxima::make-hg-info
                          :bits 0
                          :method 'maxima::hg_connection))))))))))


(defun exponential-rate (x)
  (let* ((mx (maxima::to x))
         (xx (if (maxima::complex-number-p mx #'maxima::$ratnump)
                   (bigfloat::to (maxima::$float mx))
                   x)))
                
  (multiple-value-bind (z r) (choose-z xx)
    (declare (ignore z))
     r)))

(defun bf-psi (n z)
   (bigfloat::to (maxima::mfuncall 'maxima::$bfpsi (maxima::to n) (maxima::to z) 100)))

(defun correct-bits (err f)
  (let* ((macheps (epsilon f))
         (denom (abs f))
         (max-bits  (if (floatp (realpart f))
                           (float-digits (realpart f))
                        maxima::fpprec)))
    (cond
      ((zerop macheps) max-bits)

      ((zerop err)
       (min max-bits (- (log macheps 2))))

      ((zerop denom)
       0) ;this is maybe too harsh?

      (t
       (max 0
            (min (- (log macheps 2))
                 max-bits
                 (- (log (/ err denom) 2))))))))

(defun hg-integer-a-b-inverse (a b c x)
  (handler-case
      (hg-integer-a-b-inverse-aux a b c x)
    (floating-point-overflow ()
      (maxima::bind-fpprec (max (maxima::bits-to-digits (float-digits 1.0d0)) (* 2 maxima::$fpprec))
      (hg-integer-a-b-inverse-aux
       (* a (bigfloat::to maxima::*bigfloatone*))
       (* b (bigfloat::to maxima::*bigfloatone*))
       (* c (bigfloat::to maxima::*bigfloatone*))
       (* x (bigfloat::to maxima::*bigfloatone*)))))))

(defun hg-integer-a-b-inverse-aux (a b c x)
  (let ((methd 'maxima::$hg_integer_a_b))
    (cond ((> (abs x) 1)

           (let* ((aa (min a b))
                  (bb (max a b)))

             (multiple-value-bind (f1 info-1)
                 (hg-integer-a-b-inverse-polynomial-part aa bb c x)

               (multiple-value-bind (f2 info-2)
                   (hg-integer-a-b-inverse-helper aa bb c x)

                 (cond ((and f1 f2)
                        (let* ((err1 (maxima::hg-info-estimated-error info-1))
                               (err2 (maxima::hg-info-estimated-error info-2))
                               (f (+ f1 f2))
                               (err (+ err1 err2 (* (epsilon x) (map-abs-onto-complex f))))
                               (bits-real (correct-bits (realpart err) (realpart f)))
                               (bits-imag (correct-bits (imagpart err) (imagpart f)))
                               (bits (min bits-real bits-imag)))
                          (values
                           f
                            (maxima::make-hg-info
                             :bits (- (maxima::$round (maxima::to bits)) 23)
                             :estimated-error err
                             :method methd))))

                       (t
                        (values nil
                                (maxima::make-hg-info
                                 :bits 0
                                 :method methd))))))))

          (t
           (values nil
                   (maxima::make-hg-info
                    :bits 0
                    :method methd))))))

(defun hg-integer-a-b-inverse-polynomial-part (a b c x)

  (let* ((m   (bigfloat::to (maxima::$rationalize (maxima::to (- b a)))))
         (macheps (epsilon x))
         (bfm (- b a)))

    (when (zerop m)
      (return-from hg-integer-a-b-inverse-polynomial-part
        (values 
          0
          (maxima::make-hg-info 
             :method 'maxima::$hg_integer_a_b
             :estimated-error 0))))

    (let* ((term (/ (gamma-quotient c bfm (- c a) (+ a bfm))
                    (expt (- x) a)))
           (sum term)
           (comp 0)
           (sum-abs (map-abs-onto-complex term)))

      (flet ((next-term (q k)
               (/ (* q
                     (+ k a)
                     (+ k a (- c) 1))
                  (* x
                     (+ k 1)
                     (+ k (- bfm) 1)))))

        ;; k=0 produces summand(1)
        ;; k=m-2 produces summand(m-1)

        (dotimes (k (1- m))
          (setq term (next-term term k))
          (setq sum-abs (+ sum-abs (map-abs-onto-complex term)))
          (multiple-value-bind (new-sum new-comp)
              (kahan-add sum comp term)
            (setq sum new-sum)
            (setq comp new-comp)))

        (values sum 
           (maxima::make-hg-info 
             :method 'maxima::$hg_integer_a_b
             :estimated-error (* 2 macheps sum-abs)))))))

;; Sum(cf(k) w(k),k,0,inf)
(defun hg-integer-a-b-inverse-helper (a b c x)
  (let* ((macheps (epsilon x))
         (m (maxima::$rationalize (maxima::to (- b a))))
         (bfm (- b a))
         (cf (/ (gamma-quotient c 1 a (+ m 1)) (* (expt x m) (expt (- x) a))))
         (term 0)
         (c-comp 0)
         ;; (log(-x)-psi[0](m+a)+psi[0](m+1)-psi[0](-m+c-a)-%gamma)/gamma(-m+c-a)
         (w (* (bf-recp-gamma (- c a bfm))
               (+ (log (- x))
                 (bf-psi 0 1)
                 (bf-psi 0 (+ bfm 1))
                 (- (bf-psi 0 (+ a bfm)))
                 (- (bf-psi 0 (- c a bfm))))))

         (sum (* cf w))
         (sum-abs (map-abs-onto-complex sum))
         ;; convergence bookkeeping
         (repeat-count 0)
         (kk 0))

    ;; W(k+1) = (c - a - k - m - 1)*W(k) + (1 + (c - a - k - m - 1)*(1/(k + 1) + 1/(k + m + 1) - 1/(a + k + m))) / gamma(c - a - k - m)
    (flet ((next-cf (cf k)
             (/ (* (- cf) (+ k a bfm)) (* x (+ k 1) (+ k bfm 1)))) ; -cf * (k+a+m)/(x * (k+1) * (k+m+1))

           (next-w (w k)
             (+ 
                (* (- c a k bfm 1) w)
                (* (bf-recp-gamma (- c a k bfm))
                  (+ 1 
                      (* (- c a k bfm 1)
                      (+
                         (/ 1 (+ k 1))
                         (/ 1 (+ k bfm 1))
                         (- (/ 1 (+ a k bfm))))))))))

      (do ((k 0 (1+ k)))
          ((or (>= repeat-count 3)
               (>= k +max-series-iterations+)))
          (setq kk k)
          (setq cf (next-cf cf k))
          (setq w (next-w w k))
          (setq term (* cf w))
          (setq sum-abs (+ sum-abs (map-abs-onto-complex term)))

          ;; Kahan accumulation
          (multiple-value-setq (sum c-comp)
           (kahan-add sum c-comp term))
          ;; Convergence check--maybe this should be more closely tied to the asymptotics?
          (if (< (complex-max-norm term) (* macheps (complex-max-norm sum)))
             (incf repeat-count)
             (setf repeat-count 0)))

        (cond ((>= kk +max-series-iterations+)
                 (values 
                   nil
                   (maxima::make-hg-info
                     :bits 0)))
              (t 
                (let* ((err (* 2 macheps sum-abs))
                       (bbits (min 
                               (correct-bits (realpart err) (realpart sum))
                               (correct-bits (imagpart err) (imagpart sum)))))
                (values sum 
                   (maxima::make-hg-info
                    :bits (maxima::$round (maxima::to bbits))
                    :method 'maxima::hg_integer_a_b
                    :estimated-error err
                    :notes 'non-integer-case))))))))

(defun hg-c-a-b-positive-integer-1-x-polynomial-part (a b c x) 
  (let* ((methd 'maxima::$hg_c_a_b_positive_integer_1_x)
         (bfm (- c a b))
         (m (bigfloat::to
             (maxima::$rationalize
              (maxima::to bfm))))
         (macheps (epsilon x)))

    (when (zerop m)
      (return-from hg-c-a-b-positive-integer-1-x-polynomial-part
        (values
         0
         (maxima::make-hg-info
          :estimated-error 0
          :method methd))))

    (let* ((term (gamma-quotient c
                                 bfm
                                 (+ a bfm)
                                 (+ b bfm)))
           (sum term)
           (comp 0)
           (sum-abs (abs term)))

      (flet ((next-term (q k)
               (/ (* q
                     (+ k a)
                     (+ k b)
                     (- x 1))
                  (* (+ k 1)
                     (- bfm k 1)))))

        ;; k = 0 gives summand(1).
        ;; k = m-2 gives summand(m-1).

        (dotimes (k (1- m))
          (setf term (next-term term k)
                sum-abs (+ sum-abs (abs term)))

          (multiple-value-bind (new-sum new-comp)
              (kahan-add sum comp term)
            (setf sum new-sum
                  comp new-comp))))

      (values
       sum
       (maxima::make-hg-info
        :estimated-error (* 2 macheps sum-abs)
        :method methd)))))

(defun hg-c-a-b-integer-reflect (a b c x)

  (let* ((z (- 1 x))
         (methd 'maxima::$hg_c_a_b_integer_reflect))
    (cond

      ((and  (< (abs z) 1) (maxima::fp-integer-p (- c a b)) (<  (- c a b) 0))
        ;; Apply Euler transform and try again.
        (let ((q (expt (- 1 x) (- c a b))))
            (multiple-value-bind (f info)
              (hg-c-a-b-integer-reflect (- c a) (- c b) c x)
              (values (* q f)
                (maxima::make-hg-info
                  :bits (maxima::hg-info-bits info)
                  :method methd
                  :estimated-error (abs (* q (maxima::hg-info-estimated-error info))))))))
      ((and (maxima::fp-integer-p (- c a b))
            (>= (- c a b) 0)
            (< (abs z) 1))

       (multiple-value-bind (f1 info-1)
           (hg-c-a-b-positive-integer-1-x-polynomial-part a b c x)

         (multiple-value-bind (f2 info-2)
             (hg-c-a-b-positive-integer-1-x-helper a b c x)

           (cond
             ((and f1 f2)
              (let* ((err1 (maxima::hg-info-estimated-error info-1))
                     (err2 (maxima::hg-info-estimated-error info-2))
                     (err (+ err1 err2))
                     (f (+ f1 f2))
                     (bits-real (correct-bits (realpart err)
                                              (realpart f)))
                     (bits-imag (correct-bits (imagpart err)
                                              (imagpart f)))
                     (bits (min bits-real bits-imag)))
                (values
                 f
                 (maxima::make-hg-info
                  :bits (maxima::$round (maxima::to bits))
                  :estimated-error err
                  :method methd))))

             (t
              (values nil
                      (maxima::make-hg-info
                       :bits 0
                       :method methd)))))))

      (t
       (values nil
               (maxima::make-hg-info
                :bits 0
                :method methd))))))

;; Sum(cf(k) * w(k), k=0..inf)
(defun hg-c-a-b-positive-integer-1-x-helper (a b c x)
  (let* ((macheps (epsilon x))
         (bfm (- c a b))

         (cf (- (* (gamma-quotient c
                                   1
                                   a
                                   b)
                   (bf-recp-gamma (+ bfm 1)))))

         (w (+ (log (- 1 x))
               (- (bf-psi 0 1))
               (- (bf-psi 0 (+ bfm 1)))
               (bf-psi 0 (+ a bfm))
               (bf-psi 0 (+ b bfm))))

         (sum (* cf w))
         (sum-abs (map-abs-onto-complex sum))

         (term 0)
         (c-comp 0)

         ;; convergence bookkeeping
         (repeat-count 0)
         (kk 0))
        
    (flet ((next-cf (cf k)
             (/ (* cf
                   (+ k a bfm)
                   (+ k b bfm)
                   (- 1 x))
                (* (+ k 1)
                   (+ k bfm 1))))

           (next-w (w k)
             (+ w
                (- (/ 1 (+ k 1)))
                (- (/ 1 (+ k bfm 1)))
                (/ 1 (+ a k bfm))
                (/ 1 (+ b k bfm)))))

      (do ((k 0 (1+ k)))
          ((or (>= repeat-count 3)
               (>= k +max-series-iterations+)))

        (setq kk k)

        (setq cf (next-cf cf k))
        (setq w (next-w w k))

        (setq term (* cf w))

        (setq sum-abs
              (+ sum-abs
                 (map-abs-onto-complex term)))

        (multiple-value-setq (sum c-comp)
          (kahan-add sum c-comp term))

        (if (< (complex-max-norm term)
               (* macheps
                  (complex-max-norm sum)))
            (incf repeat-count)
            (setf repeat-count 0)))

      (cond
        ((>= kk +max-series-iterations+)
         (values
          nil
          (maxima::make-hg-info
           :bits 0)))

        (t
         (values
          (* sum
             (expt (- x 1) bfm))
          (maxima::make-hg-info
           :bits 'not-set
           :method 'maxima::hg_c_a_b_integer
           :estimated-error
           (* 2
              macheps
              (abs (expt (- x 1) bfm))
              sum-abs))))))))

;; When a,b, c-a, or c-b \in {0,-1,-2, ...}, evaluate 2F1(a,b,c,x) using finite summation of the  Macularin series. 
(defun hg-gauss-polynomial-case (a b c x)
   ;; When x is the float of an integer, convert x to the integer.
   (flet ((maybe-rationalize (x)
            (if (maxima::fp-integer-p x)
               (maxima::$rationalize (maxima::to x))
               x)))

  (let ((methd 'maxima::$gauss_hg_polynomial)
        (aa (maybe-rationalize a))
        (bb (maybe-rationalize b))
        (cc (maybe-rationalize c))
        (cma (maybe-rationalize (- c a))) ;cma = c minus a
        (cmb (maybe-rationalize (- c b))) ;cmb = c minus b
        (xx x) ;;;(* (bigfloat::to maxima::*bigfloatone*) x))
        (candidates nil))

  ;; Gather up all possible polynomial cases into a list candidates. 
  (when (and (integerp aa) (<= aa 0))
      (push (list aa nil) candidates))

  (when (and (integerp bb) (<= bb 0))
      (push (list bb nil) candidates))

  (when (and (integerp cma) (<= cma 0))
     (push (list cma t) candidates))

  (when (and (integerp cmb) (<= cmb 0))
     (push (list cmb t) candidates))

  (cond (candidates 
      (let* ((best (car (stable-sort candidates #'> :key #'car)))
              (n (- (car best)))
              (q 1))

              (when (second best)
                  (setq q
                    (handler-case
                       (expt (- 1 x) (- c a b))
                    (floating-point-overflow ()
                       (expt (- 1 xx) (- cc aa bb)))))
                  (setq aa cma)
                  (setq bb cmb))

              (cond ((<= n +max-series-iterations+)
                (multiple-value-bind (f info)
                   (handler-case
                      (hypergeometric-2f1-series aa bb cc x n)
                      (floating-point-overflow ()
                       (hypergeometric-2f1-series aa bb cc xx n)))

                  (let ((err (maxima::hg-info-estimated-error info)))
                    (values
                      (* f q)
                      (maxima::make-hg-info
                         :bits (maxima::hg-info-bits info)
                         :estimated-error (map-abs-onto-complex (* q err))
                         :terms (+ n 1)
                         :method methd)))))
                  (t 
                    (values 
                      nil
                      (maxima::make-hg-info
                        :bits 0
                        :estimated-error 'invalid
                        :notes 'degree-too-large))))))

        (t (values 
            nil
            (maxima::make-hg-info
              :bits 0
              :estimated-error 'invalid
              :method methd)))))))

(defun hypergeometric-2f1-series (a b c x n)
  "Sum n+1 terms of the Gauss hypergeometric series using
Kahan summation, with running estimates of recurrence and
summation errors."

  (flet ((propagate-complex-error (ratio err)
           "Propagate componentwise absolute error bounds through multiplication."
           (let ((ar (abs (realpart ratio)))
                 (ai (abs (imagpart ratio)))
                 (er (realpart err))
                 (ei (imagpart err)))
             (complex
               (+ (* ar er) (* ai ei))
               (+ (* ai er) (* ar ei))))))

    (let ((term 1)
          (sum 1)
          (sum-abs 1)
          (comp 0)
          (term-error 0)
          (rec-error 0)
          (macheps (epsilon x)))

      (dotimes (k n)
        (let ((ratio
                (/ (* (+ a k) (+ b k) x)
                   (* (+ c k) (+ k 1)))))

          ;; Compute the next term.
          (setf term (* term ratio))

          ;; Propagate inherited errors and estimate new rounding errors.
          (setf term-error
                (+ (propagate-complex-error ratio term-error) (* 8 macheps (map-abs-onto-complex term))))

          ;; Accumulate recurrence errors.
          (incf rec-error term-error)

          ;; Running absolute sum for summation error estimation.
          (setf sum-abs
                (+ sum-abs (map-abs-onto-complex term)))

          ;; Kahan summation.
          (multiple-value-setq (sum comp)
            (kahan-add sum comp term))))

      (let* ((error-bound-real
               (+ (realpart rec-error)
                  (* 2 macheps (realpart sum-abs))))

             (error-bound-imag
               (+ (imagpart rec-error)
                  (* 2 macheps (imagpart sum-abs))))

             (bits
               (min
                 (correct-bits error-bound-real (realpart sum))
                 (correct-bits error-bound-imag (imagpart sum)))))

        (values
         sum
         (maxima::make-hg-info
          :bits (maxima::$round (maxima::to bits))
          :estimated-error
            (complex error-bound-real error-bound-imag)
          :terms (1+ n)
          :method 'maxima::$gauss_hg_polynomial))))))

