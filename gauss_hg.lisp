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

(defmvar $hg_bits nil
"Estimated number of correct bits in the result of the most recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar $hg_method nil
"Method used in the most recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar $hg_terms nil
"Number of termss summed in recent gauss_hg computation."
 :properties ((assign 'neverset)))

(defmvar $hg_work_bits 0
  "Working precision used on the successful pass."
  :properties ((assign 'neverset)))

(defmvar $hg_precision_depth 0
"nam"
:properties ((assign 'neverset)))

(defun multiplicative-identity (&rest a)
  "Return the appropriate multiplicative identity (1 for rational numbers, 1.0d0 for binary64, and 1.0b0 for bigfloats)
  for the numbers in the list a."
  (flet ((local-one (s) 
           (cond ((complex-number-p s #'$ratnump) 1)
                 ((complex-number-p s #'(lambda (q) (or ($ratnump q) (floatp q)))) 1.0d0)
                 ((complex-number-p s #'(lambda (q) (or ($ratnump q) (floatp q) ($bfloatp q)))) *bigfloatone*)
                 (t nil)))) ;not a complex number, return nil
    (let ((ones (mapcar #'local-one a)))
      (unless (member nil ones) ; If any element failed the check, abort numeric calculation
        (fapply 'mtimes ones)))))

(defun orthopoly-number-coerce (x one)
  (cond
    (($ratnump one)
     ($rationalize x))

    ((floatp one)
     ;; Try float conversion, but fall back to bigfloat on overflow
     (let ((f (errcatch ($float x))))
      (if f
          (car f)
          ($bfloat x))))
    (t
     ($bfloat x))))

(defmfun $rate (x)
  (multiple-value-bind (z r) (bigfloat::choose-z (bigfloat::to x))
     (declare (ignore z))
    (maxima::to r)))

(defun fp-integer-p (x)
  (integerp (maxima::$rationalize (maxima::to x))))

(defun not-negative-fp-integer-p (x)
  (or (not (fp-integer-p x)) (> x 0)))

(defun guass-hg-parameters-ok (a b c)
    (not-negative-fp-integer-p c)
    (or 
      (and (fp-integer-p a) (> a c))
      (and (fp-integer-p b) (> b c))))

(defun terminating-before-pole-p (u c)
  (and (fp-integer-p u)
       (<= u 0)
       (<= (- u) (- c))))

(defun hg-denominator-pole-p (a b c)
  (and (fp-integer-p c)
       (<= c 0)
       (not (or (terminating-before-pole-p a c)
                (terminating-before-pole-p b c)))))

(defparameter *gauss-hg-methods*
  '(bigfloat::gauss-hg-elementary-case
    bigfloat::gauss-series-polynomial-rational-case
    bigfloat::f21-numeric
    bigfloat::gauss-hg-large-x
    gauss-hg-by-nfloat
    gauss-hg-failure-method)
  "Ordered list of methods used to evaluate the Gauss hypergeometric function 2F1(a,b;c;x).
   Each method is a function of four arguments (a b c x). A method that cannot handle
   the given arguments must return nil as its primary value. A successful method returns a 
   bigfloat numeric primary value together with the estimated precision in bits.

  Each of the four arguments to a method must be bigfloat number, and the result must
  also be a bigfloat number.")

(defun gauss-hg-dispatch (a b c x)
"Evaluate the Gauss hypergeometric function 2F1(a,b;c;x) by dispatching to the methods listed in *gauss-hg-methods*."
  (dolist (method *gauss-hg-methods*)
    (multiple-value-bind (f info)
        (funcall method a b c x)
      (when f
        (return (values f info))))))

(defmfun $gauss_hg (a b c x)
  ;; Check for a domain error.
  (when (hg-denominator-pole-p a b c)
    (merror
     (intl:gettext
      "gauss_hg(~M,~M,~M,~M) is undefined because ~M is a non positive integer.")
     a b c x c))

  (when (not (and (complex-number-p a #'$numberp)
                  (complex-number-p b #'$numberp)
                  (complex-number-p c #'$numberp)
                  (complex-number-p x #'$numberp)))
    (merror
     (intl:gettext
      "Every argument to gauss_hg must be a number; found ~M, ~M, ~M, ~M~%")
     a b c x))

  (let* ((one (multiplicative-identity a b c x))
         (depth 0)
         (xr (maxima::to (bigfloat::realpart (bigfloat::to x))))

         ;; Requested precision in BITS.
         (requested-bits
           (cond (($bfloatp xr)
                  (digits-to-bits fpprec))
                 (($ratnump xr)
                  (digits-to-bits fpprec))
                 (t
                  (float-digits xr)))))

    (labels
        ((try-precision (prec)

           (when (> prec (digits-to-bits $max_fpprec))
             (merror
              "gauss_hg exceeded max_fpprec while attempting adaptive evaluation"))

           (bind-fpprec (bits-to-digits prec)

             ;; Re-coerce at the current working precision.

             (let* ((aa (bigfloat::to (orthopoly-number-coerce a one)))
                    (bb (bigfloat::to (orthopoly-number-coerce b one)))
                    (cc (bigfloat::to (orthopoly-number-coerce c one)))
                    (xx (bigfloat::to (orthopoly-number-coerce x one))))

               (multiple-value-bind (f info)
                   (gauss-hg-dispatch aa bb cc xx)

                 (let ((bits   (if info (hg-info-bits info) 0))
                       (method (and info (hg-info-method info)))
                       (n      (and info (hg-info-terms info))))

                   (if (and f
                            (or (eq bits 'maxima::$inf) (>= bits requested-bits)))

                       ;; Success

                       (progn
                         (setq $hg_bits bits)
                         (setq $hg_method method)
                         (setq $hg_terms n)
                         (setq $hg_work_bits prec)
                         (setq $hg_precision_depth depth)
                         ;; Round back to the user's requested precision.
                         (bind-fpprec
                             (bits-to-digits requested-bits)
                             (maxima::to f)))
                       ;; Retry at higher precision.
                       (progn
                         (setq one ($bfloat one))
                         (incf depth)
                         (try-precision
                          (max (* 2 prec)
                               (+ requested-bits 32)))))))))))

      (try-precision requested-bits))))

(defun gauss-hg-failure-method (a b c x)
  "Signal an error indicating that no gauss_hg evaluation method was able to handle the arguments."
  (setq $hg_bits 0)
  (setq $hg_method 'failure)
  (maxima::merror (intl:gettext  "Internal error: no gauss_hg method could evaluate 2F1(~M,~M;~M;~M).") a b c x))

(defun bits-to-digits (bits)
  "Convert a precision in bits to the corresponding number of decimal digits."
  (floor (* bits #.(log 2 10))))

(defun digits-to-bits (digits)
  "Convert a precision in decimal digits to the corresponding number of bits."
  (ceiling (* digits #.(log 10 2))))

;; Handle recalcitrant cases such as 2F1([integer,integer],[integer], |x| > 1). It also handles polynomial cases.
;; For arguments outside the unit circle, this code works around cases that require http://dlmf.nist.gov/15.8.E8 

;; This method works by dispatching hgfred and nfloat on that result.
(defun gauss-hg-by-nfloat (a b c x)
  (let* ((aa ($rationalize (maxima::to a)))
         (bb ($rationalize (maxima::to b)))
         (cc ($rationalize (maxima::to c)))
         (xx (maxima::to x))
         (bits (if (floatp x)
                   (float-digits x)
                   fpprec))
         (dig (bits-to-digits bits)))

  ;; When aa or bb is a negative integer, it's a polynomial case.
  (cond ((or (every #'integerp (list aa bb cc)) (and (integerp aa) (< aa 0)) (and (integerp bb) (< bb 0))) 
    (let* ((g (gensym))
           (expr ($hgfred (ftake 'mlist aa bb) (ftake 'mlist cc) g))
           (f (ignore-errors (ftake '$nfloat expr (ftake 'mlist (ftake 'mequal g xx)) dig)))
           (meth 'maxima::$hgfred_nfloat))
        (cond (f
               (values (bigfloat::to f) 
                 (maxima::make-hg-info
                   :bits bits
                   :method meth)))
              ;; Looks like a binary64 overflow--retry using bigfloats
              ((and (null f) (< (* 2 $fpprec) $max_fpprec))
               (bind-fpprec (* 2 $fpprec)
                 (let* ((aa ($bfloat a))
                        (bb ($bfloat b))
                        (cc ($bfloat c))
                        (xx ($bfloat xx))
                        (f (gauss-hg-by-nfloat aa bb cc xx)))
                    (if f
                      (values f 
                        (maxima::make-hg-info
                          :bits bits
                          :method meth))
                      (values nil 
                         (maxima::make-hg-info
                           :bits 0
                           :method meth))))))
                
              (t (values nil 
                  (maxima::make-hg-info
                    :bits 0
                    :method meth)))))))))

(in-package #:bigfloat)

(defparameter *hg-debug* t)

(defmacro hg-debug (fmt &rest args)
  `(when *hg-debug*
     (maxima::mtell ,fmt ,@args)))

(defmethod epsilon ((x cl:rational))
  0)

(defmethod epsilon ((x cl:complex))
  (epsilon (cl:realpart x)))

;; When z is a Maxima rational, this returns the bits in a binary64. Maybe that could be reconsidered.
(defun bits-in-number (z)
  (let ((x (maxima::to (realpart z))))
      (cond ((maxima::$bfloatp x) (car (last (car x))))
            (t (float-digits 1.0d0)))))

(defun not-negative-integer-p (x)
  (not (and (integerp x) (<= x 0))))

(defun fp-integer-p (x)
  (integerp (maxima::$rationalize (maxima::to x))))

;; check for special cases. I could special case 2f1(1,1,2,x) = -log(1-x)/x, but I'd need something like
;; nfloat to evaluate -log(1-x)/x (when x is near zero). So let's not do that.
(defun gauss-hg-elementary-case (a b c x)
  (let ((bits (bits-in-number x))
        (f
          (cond
            ((zerop x) 1)

            ((and (equal a c) (/= x 1)) (expt (- 1 x) (- b))) ; https://dlmf.nist.gov/15.4#E6

            ((and (equal b c) (/= x 1)) (expt (- 1 x) (- a))) ; https://dlmf.nist.gov/15.4#E6

            ;; Gauss theorem (http://dlmf.nist.gov/15.4.E20) & Chu-Vandermonde (https://dlmf.nist.gov/15.4#E24)
            ((and (= x 1) 
                  (not-negative-integer-p c)
                  (not-negative-integer-p (- c a b))
                  (or (> (realpart (- c a b)) 0)
                              (and (integerp a) (<= a 0))
                              (and (integerp b) (<= b 0))))
               (gamma-quotient c (- c a b) (- c a) (- c b)))

            ;; Kummer theorem (https://dlmf.nist.gov/15.4#E26)
            ((and (= x -1) (equal c (+ 1 a (- b))))
             (gamma-quotient
              (+ 1 a (- b))
              (+ 1 (/ a 2))
              (+ 1 a)
              (+ 1 (/ a 2) (- b))))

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
(defun f21-numeric (a b c x)
  (let* ((x-pfaff (/ x (- x 1))))

    (multiple-value-bind (z expo-rate real-case)
        (choose-z (bigfloat::to x))

    (when (> expo-rate 0.9999)
       (return-from f21-numeric (values nil 
          (maxima::make-hg-info
            :bits 0
            :method 'maxima::$dlmf_15_15_1))))

      (let ((z-pfaff (choose-z (bigfloat::to x-pfaff))))

        (flet ((algebraic-growth (a b c)
                 (max (realpart (+ b (- c) a -1))
                      (realpart (+ a -1 (- b))))))

          (let* ((candidates

                   (list
                     ;; identity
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

                 (best (car (stable-sort candidates #'< :key #'(lambda (w) (algebraic-growth (first w) (second w) (third w)))))))
            (destructuring-bind
                (aa bb cc xx zz rr transform)
                best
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
                    (ignore-errors (f21-numeric-helper aa bb cc xx zz rr))

                (cond (f (values (* qqq f) 
                         (maxima::make-hg-info
                           :bits bits
                           :terms nterms
                           :method 'maxima::$dlmf_15_15_1
                           :transformation transform)))
                     
                      ((and (floatp (realpart x)) (< maxima::fpprec maxima::$max_fpprec))
                       (maxima::bind-fpprec (float-digits 1.0)
                          (let ((one (bigfloat::to maxima::*bigfloatone*)))
                             (f21-numeric (* one a) (* one b) (* one c) (* one x)))))

                      (t (values nil
                           (maxima::make-hg-info
                              :method 'maxima::$dlmf_15_15_1
                              :notes 'maxima::$method_failed)))))))))))))

(defun map-abs-onto-complex (x)
  (complex (abs (realpart x)) (abs (imagpart x))))

(defun approx-equal (a b eps)
  (flet ((modified-relative-difference (a b)
          (< (abs (- a b)) (* eps (max 1 (abs a) (abs b))))))
    (and 
      (modified-relative-difference (realpart a) (realpart b))
      (modified-relative-difference (imagpart a) (imagpart b)))))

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
      
;;;;;;;;;;;;;;;;;;;;;;;
;;; ----------------------------------------------------------------------
;;; RUNERR -- value with a running absolute error estimate.
;;;
;;; A RUNERR object represents
;;;
;;;     value ± error
;;;
;;; where ERROR is a conservative absolute error bound satisfying
;;;
;;;     |true-value - value| <= error.
;;;
;;; Design choices:
;;;
;;;  1. The error estimate is an absolute error, not a relative error.
;;;     Relative errors become meaningless near zeros and during
;;;     cancellation, both of which occur naturally in the recurrences
;;;     used by the hypergeometric code.
;;;
;;;  2. Error propagation is performed using first-order forward
;;;     error analysis. This is inexpensive and sufficiently
;;;     conservative for the intended use.
;;;
;;;  3. A floating-point roundoff contribution is added at each
;;;     arithmetic operation.
;;;
;;;  4. A single scalar error bound is maintained even for complex
;;;     values. The error bound is measured using MAP-ABS-ONTO-COMPLEX,
;;;     which provides a conservative magnitude estimate for complex
;;;     quantities.
;;;
;;;  5. This machinery is intended to estimate term-generation error.
;;;     Summation error is handled separately by Kahan compensated
;;;     summation.
;;;
;;; The goal is not a rigorous interval enclosure. Instead, the goal
;;; is a lightweight, pessimistic estimate of the numerical error
;;; accumulated while constructing the terms of the hypergeometric
;;; series.
;;; ----------------------------------------------------------------------

;;; Arithmetic on RUNERR objects.
;;;
;;; The propagated error estimate is intentionally pessimistic.
;;; Since the 2F1 evaluator favors reliability over speed, false
;;; positives (unnecessary reevaluation at higher precision) are
;;; preferred to false negatives (overstated accuracy).

(defstruct (runerr
             (:constructor make-runerr (value error)))
  value
  error)

(defun runner-exact (x)
  (make-runerr x 0))

(defun runner-copy (x)
  (make-runerr (runerr-value x)
               (runerr-error x)))

(declaim (inline runner-mag runner-roundoff))

(defun runner-mag (x)
  "Magnitude used for error propagation."
  (map-abs-onto-complex x))

(defun runner-roundoff (x)
  "Bound for one floating-point rounding operation."
  (* (epsilon x)
     (runner-mag x)))

(defconstant +max-series-iterations+ 1000000
  "Hard safety ceiling to prevent infinite loops in numerical series.")

(defun f21-numeric-helper (a b c x z real-case)
  (let* ((phi (/ z (- z 1)))
         (eta (if (and (realp a) (realp b) (realp c) (realp x) real-case (< (* phi (- c (* 2 b))) 0))
                -1
                1))
         (h0 1)
         (h1 (* eta
              (if real-case  
                 (/ (* (- c (* 2 b)) x) (* c (- x 2)))      ;((c-2*b)*x)/(c*(x-2))
                 (/ (- (* c z) (* b x)) (* c (- z 1))))))    ;(c*z-b*x)/(c*(z-1))
         
         (p1 (* eta a))
         ;; initialize the partial sum s to (+ h0 (* p1 h1))) 
         (s (+ h0 (* p1 h1)))
         (c-comp 0)
         (repeat-count 0)
         (sum-abs 0)
         (macheps (epsilon x))
         (ap1 (+ a 1))
         (cp1 (+ c 1))

         (w1 (if real-case
              (* phi phi)                 ; phi^2
              (/ (* (- x z) phi phi) z))) ; (x-z) phi^2 / z

         ;; no w2 because w2 = w1.
         (w3 (if real-case
             (* (- c (* 2 b)) eta phi)                          ; (c - 2b) phi
             (/ (- (* (+ c 2) z) (* (+ b 1) x)) (- z 1))))  ; ( c z + 2 z - bx - x) phi / z
         (w4 (if real-case
             0                                  ; 0
             (- (* 2 phi) (/ (* x phi) z))))    ;(2 z - x) phi/z = 2 phi - phi*x/z
         (kk 0)
         term-val y-val  hs)

    (flet ((next-h (k h0 h1) (/ (+ (* (+ k 1) w1 h0) (* (+ w3 (* k w4)) h1)) (+ k cp1)))
           (next-cf (k q) (/ (* q eta (+ ap1 k)) (+ k 2)))) ; q*(a+k+1)/(k+2)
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

       ;;;  (maxima::mtell "eta = ~M h0 = ~M ; h1 = ~M ~%" eta h0 h1)
        (setf p1 (next-cf k p1))
        (setf term-val (* p1 h1))
        ;; accumulate the sum of the absolute values of the real & imaginary parts
        (setf sum-abs (+ sum-abs (map-abs-onto-complex term-val)))
        ;; Kahan accumulation
        (multiple-value-setq (s c-comp y-val)
           (kahan-add s c-comp term-val))
        ;; Convergence check--maybe this should be more closely tied to the asymptotics?
          (if (< (complex-max-norm y-val) (* macheps (complex-max-norm s)))
             (incf repeat-count)
             (setf repeat-count 0))))

      ;; --- Compute success or failure using the Kahan summation error bound.
      (flet ((correct-bits (err f)
         (let ((denom (max (abs f) macheps)))
           (if (<= err macheps)
               (- (log macheps 2))
               (max 0 (- (log (/ err denom) 2)))))))

      (let* ((cnst (expt (- 1 z) (- a)))
             (error-bound-real (* 2 macheps  (realpart sum-abs))) ; absolute error, not relative error
             (error-bound-imag (* 2 macheps (imagpart sum-abs)))
             (bits (min 
                     (correct-bits error-bound-real (realpart s))
                     (correct-bits error-bound-imag (imagpart s)))))

        ;; Ensure we didn't bail out purely due to hitting the safety ceiling. Should never happen.
        (when (>= kk +max-series-iterations+)
         (values nil 0 nil))

        ;;;;   (maxima::mtell "terms = ~M, error_re = ~M  ~%" kk error-bound-real)
        (let ((bbits (maxima::$round (maxima::to bits))))
            (values (* cnst s) bbits kk))))))

(defun bf-gamma (x)
  (bigfloat::to (maxima::ftake 'maxima::%gamma (maxima::to x))))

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
  (labels ((fp-integer-p (x)
           (integerp (maxima::$rationalize (maxima::to x))))
    
         (gamma-pole-p (x)
           (and (fp-integer-p x) (<= x 0))))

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

(defun inner-product-with-error-estimate (a1 a2 x1 x2 bits1 bits2)
  "Compute a1*x1 + a2*x2."
  (let* ((term1 (* a1 x1))
         (term2 (* a2 x2))
         (value (+ term1 term2))

         (err1 (* (abs term1)
                  (expt 2 (- bits1))))

         (err2 (* (abs term2)
                  (expt 2 (- bits2))))

         (abs-error (+ err1 err2))

         (correct-bits
           (if (<= abs-error 0)
               107           ; this needs to be fixed
               (max 0
                    (floor
                     (log (/ (abs value)
                             (max abs-error
                                  (epsilon value)))
                          2))))))

    (values value 
       (maxima::make-hg-info
        :bits  correct-bits 
        :method 'maxima::$hg_connection_id))))

(in-package :bigfloat)
(defun hg-connection-inverse (a b c x)
  (let* ((z (/ 1 x))
         (coeff1 0)
         (coeff2 0)
         (f1 0)
         (f2 0)
         (bits1 0)
         (bits2 0))

    (cond ((fp-integer-p (- a b))
           (hg-integer-a-b-large-x a b c x))

          (t 

    (multiple-value-bind (A1 A-status)
        (gamma-quotient c (- b a) b (- c a))

      (multiple-value-bind (B1 B-status)
          (gamma-quotient c (- a b) a (- c b))

        ;; Logarithmic / exceptional cases.
        (when (or (eq A-status :exceptional)
                  (eq B-status :exceptional))
          (return-from hg-connection-inverse
            (values nil 0 :exceptional)))

        ;; First contribution.
        (unless (eq A-status :zero)
          (setf coeff1 (* A1 (expt (- x) (- a))))
          (multiple-value-bind (ff info)
              (f21-numeric a
                           (+ a 1 (- c))
                           (+ a 1 (- b))
                           z)
            (setf f1 ff
                  bits1 (maxima::hg-info-bits info))))

        ;; Second contribution.
        (unless (eq B-status :zero)
          (setf coeff2 (* B1 (expt (- x) (- b))))
          (multiple-value-bind (ff info)
              (f21-numeric b
                           (+ b 1 (- c))
                           (+ b 1 (- a))
                           z)
            (setf f2 ff
                  bits2 (maxima::hg-info-bits info))))

        (inner-product-with-error-estimate
         coeff1 coeff2
         f1 f2
         bits1 bits2)))))))

(defun hg-connection-reflect (a b c z)
  (let* ((w (- 1 z))
         (coeff1 0)
         (coeff2 0)
         (f1 0)
         (f2 0)
         (bits1 0)
         (bits2 0))

    (multiple-value-bind (A1 A-status)
        (gamma-quotient c (- c a b) (- c a) (- c b))

      (multiple-value-bind (B1 B-status)
          (gamma-quotient c (+ a b (- c)) a b)

        ;; Logarithmic / exceptional cases.
        (when (or (eq A-status :exceptional)
                  (eq B-status :exceptional))
          (return-from hg-connection-reflect
            (values nil 0 :exceptional)))

        ;; First contribution.
        (unless (eq A-status :zero)
          (setf coeff1 A1)
          (multiple-value-bind (ff info)
              (f21-numeric a
                           b
                           (+ a b (- c) 1)
                           w)
            (setf f1 ff
                  bits1 (maxima::hg-info-bits info))))

        ;; Second contribution.
        (unless (eq B-status :zero)
          (setf coeff2 (* B1 (expt w (+ c (- a) (- b)))))
          (multiple-value-bind (ff info)
              (f21-numeric (- c a)
                           (- c b)
                           (+ (- c) a b 1)
                           w)
            (setf f2 ff
                  bits2 (maxima::hg-info-bits info))))

        (inner-product-with-error-estimate
         coeff1 coeff2
         f1 f2
         bits1 bits2)))))

(defun hg-connection-one-minus-inverse (a b c z)
  (let* ((w (- 1 (/ 1 z)))
         (coeff1 0)
         (coeff2 0)
         (f1 0)
         (f2 0)
         (bits1 0)
         (bits2 0))

    (multiple-value-bind (A1 A-status)
        (gamma-quotient c (- c a b) (- c a) (- c b))

      (multiple-value-bind (B1 B-status)
          (gamma-quotient c (+ a b (- c)) a b)

        ;; Logarithmic / exceptional cases.
        (when (or (eq A-status :exceptional)
                  (eq B-status :exceptional))
          (return-from hg-connection-one-minus-inverse
            (values nil 0 :exceptional)))

        ;; First contribution.
        (unless (eq A-status :zero)
          (setf coeff1 (* A1 (expt z (- a))))
          (multiple-value-bind (ff info)
              (f21-numeric a
                           (+ a 1 (- c))
                           (+ a b (- c) 1)
                           w)
            (setf f1 ff
                  bits1 (maxima::hg-info-bits info))))

        ;; Second contribution.
        (unless (eq B-status :zero)
          (setf coeff2 (* B1 (expt z (- a c)) (expt (- 1 z) (- c a b))))
          (multiple-value-bind (ff info)
              (f21-numeric (- c a)
                           (- 1 a)
                           (+ 1 (- c a b))
                           w)
            (setf f2 ff
                  bits2 (maxima::hg-info-bits info))))

        (inner-product-with-error-estimate
         coeff1 coeff2
         f1 f2
         bits1 bits2)))))

(defun hg-connection-inverse-of-one-minus (a b c z)
  (let* ((w (/ 1 (- 1 z)))
         (coeff1 0)
         (coeff2 0)
         (f1 0)
         (f2 0)
         (bits1 0)
         (bits2 0))

    (multiple-value-bind (A1 A-status)
        (gamma-quotient c (- b a) b (- c a))

      (multiple-value-bind (B1 B-status)
          (gamma-quotient c (- a b) a (- c b))

        ;; Logarithmic / exceptional cases.
        (when (or (eq A-status :exceptional)
                  (eq B-status :exceptional))
          (return-from hg-connection-inverse-of-one-minus
            (values nil 0 :exceptional)))

        ;; First contribution.
        (unless (eq A-status :zero)
          (setf coeff1 (* A1 (expt (- 1 z) (- a))))
          (multiple-value-bind (ff info)
              (f21-numeric a
                           (- c b)
                           (+ a (- b) 1)
                           w)
            (setf f1 ff
                  bits1 (maxima::hg-info-bits info))))

        ;; Second contribution.
        (unless (eq B-status :zero)
          (setf coeff2 (* B1 (expt (- 1 z) (- b))))
          (multiple-value-bind (ff info)
              (f21-numeric b
                           (- c a)
                           (+ b (- a) 1)
                           w)
            (setf f2 ff
                  bits2 (maxima::hg-info-bits info))))

        (inner-product-with-error-estimate
         coeff1 coeff2
         f1 f2
         bits1 bits2)))))

;;;Power series centered at zero--I hope this isn't needed.

(defun hypergeometric-2f1-series (a b c x)
  (labels ((kahan-add (term sum comp)
             (let* ((y (- term comp))
                    (new-sum (+ sum y))
                    (new-comp (- (- new-sum sum) y)))
               (values new-sum new-comp))))

    (let ((term 1)
          (sum 1)
          (sum-abs 1)
          (comp 0)
          (repeat-count 0)
          (sum-save)
          (tol (* 128 (epsilon x))) ;; 128 is a "magic number"
          (macheps (epsilon x))
          (kk 0))

         (do ((k 0 (1+ k)))
          ((>= repeat-count 3))
          (setf kk k)
          (setf term (* term (/ (* (+ a k) (+ b k) x) (* (+ c k) (+ k 1)))))
          ;; Running absolute sum for error estimation.
          (setf sum-abs (+ sum-abs (map-abs-onto-complex term)))
          ;; Kahan summation.
          (setq sum-save sum)
          (multiple-value-setq (sum comp)
            (kahan-add term sum comp))
        ;; Require several consecutive equal
        (if (eql sum sum-save)
            (incf repeat-count)
            (setf repeat-count 0)))

          (flet ((correct-bits (err f)
               (if (<= err tol)
                     (- (log tol 2))
                     (max 0 (- (log (abs (/ err f)) 2))))))

      (let* ((error-bound-real (* 2 macheps  (realpart sum-abs))) ; absolute error, not relative error
             (error-bound-imag (* 2 macheps (imagpart sum-abs)))
             (bits (min 
                     (correct-bits error-bound-real (realpart sum))
                      (correct-bits error-bound-imag (imagpart sum)))))

        (let ((bbits (maxima::$round (maxima::to bits))))
            (values sum bbits kk)))))))


(defun exponential-rate (x)
  (multiple-value-bind (z r) (choose-z x)
    (declare (ignore z))
     r))

;; This needs work--each connection formula has a restriction; for example:
;;   (i) the 1/x formula doesn't allow a-b to be an integer
;;   (ii) the 1/(1-x) formula doesn't allow a-b to be an integer
;;   (iii) the 1-x formula doesn't allow c-a-b to be an integer
;;   (iv) the 1-1/x formulat doesn't allow c-a-b to be an integer.

(defun approx-integer-p (x)
  (let ((z (maxima::to x)))
    (eql (maxima::ftake 'maxima::$floor z) (maxima::ftake 'maxima::$ceiling z))))

(defun gauss-hg-large-x (a b c x)
   "Evaluate 2F1(a,b;c;x) using a large-|x| connection formula."

  (when (< (abs x) 1)
    (return-from gauss-hg-large-x
      (values nil 
          (maxima::make-hg-info
              :bits 0
              :method 'maxima::$gauss_large_x))))


  (let* ((candidates nil))
         (push (list (exponential-rate (/ 1 x)) :inverse) candidates)
         (push (list (exponential-rate (/ 1 (- 1 x))) :inverse-of-one-minus) candidates)

      (when (not (approx-integer-p (- c (+ a b))))
           (push (list (exponential-rate (- 1 x)) :reflect) candidates)
           (push (list (exponential-rate (- 1 (/ 1 x))) :one-minus-inverse) candidates))

     (let* ((best (car (stable-sort candidates #'< :key #'car)))
            (transform (cadr best)))
          
    (hg-debug "Large x transform = ~M ~%" transform)

    (case transform
      (:inverse             (hg-connection-inverse a b c x))
      (:reflect             (hg-connection-reflect a b c x))
      (:one-minus-inverse   (hg-connection-one-minus-inverse a b c x))
      (:inverse-of-one-minus (hg-connection-inverse-of-one-minus a b c x)) 
      ((otherwise (values nil 
          (maxima::make-hg-info
                           :bits 0
                           :method 'maxima::$gauss_large_x))))))))



(in-package :maxima)

(defmfun $gauss_series (a b c x)
    (let* ((one (multiplicative-identity a b c x))
           (aa (bigfloat::to (orthopoly-number-coerce a one)))
           (bb (bigfloat::to (orthopoly-number-coerce b one)))
           (cc (bigfloat::to (orthopoly-number-coerce c one)))
           (xx (bigfloat::to (orthopoly-number-coerce x one))))
     
      (maxima::to  (bigfloat::hypergeometric-2f1-series aa bb cc xx))))


(defmfun $gauss_polynomial (a b c x)
   (cond ((maxima::hg-denominator-pole-p a b c) nil)
         ((and (or (and (integerp a) (< a 1))
                    (and (integerp b) (< b 1)))   
                (complex-number-p a #'$ratnump)
                (complex-number-p b #'$ratnump)
                (complex-number-p c #'$ratnump)
                (complex-number-p x #'$ratnump))
          (let ((aa (bigfloat::to a))
                (bb (bigfloat::to b))
                (cc (bigfloat::to c))
                (xx (bigfloat::to x)))
          (maxima::to (bigfloat::gauss-series-polynomial-rational-case aa bb cc xx))))
          (t nil)))

(defun gauss-hg-polynomial-case-p (a b c x)
  (let ((aa (maxima::to a))
        (bb (maxima::to b))
        (cc (maxima::to c))
        (xx (maxima::to x)))
    (and (or (and (integerp aa) (< aa 1)) (and (integerp bb) (< bb 1)))   
         (maxima::complex-number-p aa #'$ratnump)
         (complex-number-p bb #'$ratnump)
         (complex-number-p cc #'$ratnump)
         (complex-number-p xx #'$ratnump))))

(in-package #:bigfloat)

(defun gauss-series-polynomial-rational-case (a b c x)
        (cond
              ((maxima::gauss-hg-polynomial-case-p a b c x)
                (flet ((next-cf (q k) (/ (* q x (+ k a) (+ k b)) (* (+ k 1) (+ k c)))))
                  (let ((term 1) 
                        (s 0)
                        (n (cond ((and (integerp a) (<= a 0)
                                         (integerp b) (<= b 0))
                                         (- (max a b)))

                                        ((and (integerp a) (<= a 0))
                                          (- a))

                                        (t
                                          (- b)))))

               (dotimes (k n)
                 (setq s (+ s term))
                 (setq term (next-cf term k)))
                
                (values (+ s term) 
                    (maxima::make-hg-info
                           :bits 'maxima::$inf
                           :terms n
                           :method 'maxima::$polynomial_case)))))
             (t 
                (values nil 
                    (maxima::make-hg-info
                      :bits 0)))))

(defun bf-psi (n z)
   (bigfloat::to (maxima::mfuncall 'maxima::$bfpsi (maxima::to n) (maxima::to z) 100)))

(defun correct-bits (err f)
  (let* ((macheps (epsilon f))
         (denom (max macheps (abs f))))
    (if (<= err macheps)
        (- (log macheps 2))
        (max 0 (- (log (/ err denom) 2))))))

(defun hg-integer-a-b-large-x (a b c x)
  (let ((methd 'maxima::$hg_integer_a_b))
    (cond ((and (approx-integer-p a)
                (approx-integer-p b)
                (> (abs x) 1))

           (let* ((aa (min a b))
                  (bb (max a b)))

             (multiple-value-bind (f1 info-1)
                 (hg-integer-a-b-large-x-polynomial-part aa bb c x)

               (multiple-value-bind (f2 info-2)
                   (hg-integer-a-b-large-x-helper aa bb c x)

                 (cond ((and f1 f2)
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
                             :bits bits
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

(defun hg-integer-a-b-large-x-polynomial-part (a b c x)

  (let* ((m   (bigfloat::to (maxima::$rationalize (maxima::to (- b a)))))
         (macheps (epsilon x))
         (bfm (- b a)))

    (when (zerop m)
      (return-from hg-integer-a-b-large-x-polynomial-part
        (values 
          0
          (maxima::make-hg-info 
             :estimated-error 0))))

    (let* ((term (/ (gamma-quotient c bfm (- c a) (+ a bfm))
                    (expt (- x) a)))
           (sum term)
           (comp 0)
           (sum-abs (abs term)))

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

          (setq sum-abs (+ sum-abs (abs term)))

          (multiple-value-bind (new-sum new-comp y-val)
              (kahan-add sum comp term)
            (declare (ignore y-val))
            (setq sum new-sum)
            (setq comp new-comp)))

        (values sum 
           (maxima::make-hg-info 
             :estimated-error (* 2 macheps sum-abs)))))))

;; Sum(cf(k) w(k),k,0,inf)
(defun hg-integer-a-b-large-x-helper (a b c x)
  (let* ((macheps (epsilon x))
         (m (maxima::$rationalize (maxima::to (- b a))))
         (bfm (- b a))
         (cf (/ (gamma-quotient c 1 a (+ m 1)) (* (expt x m) (expt (- x) a))))
         (term 0)
         (c-comp 0)
         (y-val 0)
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
          (multiple-value-setq (sum c-comp y-val)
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
                (values sum 
                   (maxima::make-hg-info
                    :bits 'not-set
                    :estimated-error (* 2 macheps sum-abs))))))))

;;;;;;;;;;;;;;;integer-a-b-large-1-x code ;;;;;;;;;;;;;;;;;;;;;;

(defun hg-integer-a-b-large-1-x (a b c x)
  (let ((methd 'maxima::$hg_integer_a_b_large_1_x))
    (cond
      ((and (approx-integer-p a)
            (approx-integer-p b)
            (> (abs (- 1 x)) 1))

       (let* ((aa (min a b))
              (bb (max a b)))

         (multiple-value-bind (f1 info-1)
             (hg-integer-a-b-large-1-x-polynomial-part aa bb c x)

           (multiple-value-bind (f2 info-2)
               (hg-integer-a-b-large-1-x-helper aa bb c x)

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
                    :bits bits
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
                :method methd)))))


(defun hg-integer-a-b-large-1-x-polynomial-part (a b c x)

  (let* ((m (bigfloat::to
             (maxima::$rationalize
              (maxima::to (- b a)))))
         (macheps (epsilon x))
         (bfm (- b a)))

    (when (zerop m)
      (return-from hg-integer-a-b-large-1-x-polynomial-part
        (values
         0
         (maxima::make-hg-info
          :estimated-error 0))))

    (let* ((term (gamma-quotient c
                                 bfm
                                 (- c a)
                                 (+ a bfm)))
           (sum term)
           (comp 0)
           (sum-abs (abs term)))

      (flet ((next-term (q k)
               (/ (* q (+ k a))
                  (* (+ k 1)
                     (- bfm k 1)
                     (- x 1)))))

        ;; k=0 produces summand(1)
        ;; k=m-2 produces summand(m-1)

        (dotimes (k (1- m))

          (setq term (next-term term k))

          (setq sum-abs (+ sum-abs (abs term)))

          (multiple-value-bind (new-sum new-comp y-val)
              (kahan-add sum comp term)
            (declare (ignore y-val))
            (setq sum new-sum)
            (setq comp new-comp)))

        (values
         (* sum (expt (- 1 x) (- a)))
         (maxima::make-hg-info
          :estimated-error
          (* 2 macheps
             (abs (expt (- 1 x) (- a)))
             sum-abs)))))))


;; Sum(cf(k) w(k),k,0,inf)
(defun hg-integer-a-b-large-1-x-helper (a b c x)

  (let* ((macheps (epsilon x))
         (m (maxima::$rationalize
             (maxima::to (- b a))))
         (sum-abs 0)
         (bfm (- b a))

         (cf (/ (* (if (oddp m) -1 1)
                    (gamma-quotient c
                                    1
                                    a
                                    (- c a bfm)))
                (* (gamma (+ bfm 1))
                   (expt (- 1 x) bfm))))

         (term 0)
         (c-comp 0)
         (y-val 0)

         (w (+ (log (- 1 x))
               (bf-psi 0 1)
               (bf-psi 0 (+ bfm 1))
               (- (bf-psi 0 (+ a bfm)))
               (- (bf-psi 0 (- c a)))))

         (sum (* cf w))
         (sum-abs (map-abs-onto-complex sum))

         ;; convergence bookkeeping
         (repeat-count 0)
         (kk 0))

    (flet ((next-cf (cf k)
             (/ (* cf (+ k a bfm))
                (* (- 1 x)
                   (+ k 1)
                   (+ k bfm 1)
                   (+ (- c a) k))))

           (next-w (w k)
             (+ w
                (/ 1 (+ k 1))
                (/ 1 (+ k bfm 1))
                (- (/ 1 (+ a k bfm)))
                (- (/ 1 (+ (- c a) k))))))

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

        ;; Kahan accumulation
        (multiple-value-setq (sum c-comp y-val)
          (kahan-add sum c-comp term))

        ;; Convergence check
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
             (expt (- 1 x) (- a bfm)))
          (maxima::make-hg-info
           :bits 'not-set
           :estimated-error
           (* 2
              macheps
              (abs (expt (- 1 x) (- a bfm)))
              sum-abs))))))))

;;;;;;

(defun hg-c-a-b-positive-integer-1-x (a b c x)
  (let ((methd 'maxima::$hg_c_a_b_positive_integer_1_x))
    (cond
      ((and (approx-integer-p (- c a b))
            (>= (- c a b) 0)
            (> (abs (- 1 x)) 1))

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
                  :bits bits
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
                :method methd)))))))


(defun hg-c-a-b-positive-integer-1-x-polynomial-part (a b c x)

  (let* ((m (bigfloat::to
             (maxima::$rationalize
              (maxima::to (- c a b)))))
         (bfm (- c a b))
         (macheps (epsilon x)))

    (when (zerop m)
      (return-from hg-c-a-b-positive-integer-1-x-polynomial-part
        (values
         0
         (maxima::make-hg-info
          :estimated-error 0))))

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

        ;; k=0 gives summand(1)
        ;; k=m-2 gives summand(m-1)

        (dotimes (k (1- m))

          (setq term (next-term term k))

          (setq sum-abs (+ sum-abs (abs term)))

          (multiple-value-bind (new-sum new-comp y-val)
              (kahan-add sum comp term)
            (declare (ignore y-val))
            (setq sum new-sum)
            (setq comp new-comp)))

        (values
         sum
         (maxima::make-hg-info
          :estimated-error (* 2 macheps sum-abs)))))))


;; Sum(cf(k) * w(k), k=0..inf)
(defun hg-c-a-b-positive-integer-1-x-helper (a b c x)

  (let* ((macheps (epsilon x))
         (m (maxima::$rationalize
             (maxima::to (- c a b))))
         (bfm (- c a b))

         (cf (- (/ (gamma-quotient c
                                   1
                                   a
                                   b)
                   (gamma (+ bfm 1)))))

         (w (+ (log (- 1 x))
               (- (bf-psi 0 1))
               (- (bf-psi 0 (+ bfm 1)))
               (bf-psi 0 (+ a bfm))
               (bf-psi 0 (+ b bfm))))

         (sum (* cf w))
         (sum-abs (map-abs-onto-complex sum))

         (term 0)
         (c-comp 0)
         (y-val 0)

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

        (multiple-value-setq (sum c-comp y-val)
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
           :estimated-error
           (* 2
              macheps
              (abs (expt (- x 1) bfm))
              sum-abs))))))))

;;;;;;;;;;;;;;;;

(defun hg-c-a-b-positive-integer-large-x (a b c x)
  (let ((methd 'maxima::$hg_c_a_b_positive_integer_large_x))
    (cond
      ((and (approx-integer-p (- c a b))
            (>= (- c a b) 0)
            (> (abs x) 1))

       (multiple-value-bind (f1 info-1)
           (hg-c-a-b-positive-integer-large-x-polynomial-part a b c x)

         (multiple-value-bind (f2 info-2)
             (hg-c-a-b-positive-integer-large-x-helper a b c x)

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
                  :bits bits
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


(defun hg-c-a-b-positive-integer-large-x-polynomial-part (a b c x)

  (let* ((m (bigfloat::to
             (maxima::$rationalize
              (maxima::to (- c a b)))))
         (bfm (- c a b))
         (macheps (epsilon x)))

    (when (zerop m)
      (return-from hg-c-a-b-positive-integer-large-x-polynomial-part
        (values
         0
         (maxima::make-hg-info
          :estimated-error 0))))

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
                     (- (+ b bfm) k 1)
                     (- 1 (/ 1 x)))
                  (* (+ k 1)
                     (- bfm k 1)))))

        ;; k=0 produces summand(1)
        ;; k=m-2 produces summand(m-1)

        (dotimes (k (1- m))

          (setq term (next-term term k))

          (setq sum-abs (+ sum-abs (abs term)))

          (multiple-value-bind (new-sum new-comp y-val)
              (kahan-add sum comp term)
            (declare (ignore y-val))
            (setq sum new-sum)
            (setq comp new-comp)))

        (values
         (* (expt x (- a)) sum)
         (maxima::make-hg-info
          :estimated-error
          (* 2
             macheps
             (abs (expt x (- a)))
             sum-abs)))))))


;; Sum(cf(k) w(k),k,0,inf)
(defun hg-c-a-b-positive-integer-large-x-helper (a b c x)

  (let* ((macheps (epsilon x))
         (m (maxima::$rationalize
             (maxima::to (- c a b))))
         (bfm (- c a b))

         (cf (- (/ (* (gamma-quotient c
                                      1
                                      a
                                      b)
                       (expt (- 1 (/ 1 x))
                             bfm))
                    (gamma (+ bfm 1)))))

         (w (+ (log (/ (- 1 x) x))
               (- (bf-psi 0 1))
               (- (bf-psi 0 (+ bfm 1)))
               (bf-psi 0 (+ a bfm))
               (bf-psi 0 b)))

         (sum (* cf w))
         (sum-abs (map-abs-onto-complex sum))

         (term 0)
         (c-comp 0)
         (y-val 0)

         ;; convergence bookkeeping
         (repeat-count 0)
         (kk 0))

    (flet ((next-cf (cf k)
             (/ (* (- cf)
                   (+ k a bfm)
                   (- b k 1)
                   (- 1 (/ 1 x)))
                (* (+ k 1)
                   (+ k bfm 1))))

           (next-w (w k)
             (+ w
                (- (/ 1 (+ k 1)))
                (- (/ 1 (+ k bfm 1)))
                (/ 1 (+ a k bfm))
                (- (/ 1 (- b k 1))))))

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

        ;; Kahan accumulation
        (multiple-value-setq (sum c-comp y-val)
          (kahan-add sum c-comp term))

        ;; Convergence check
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
          (* (expt x (- a)) sum)
          (maxima::make-hg-info
           :bits 'not-set
           :estimated-error
           (* 2
              macheps
              (abs (expt x (- a)))
              sum-abs))))))))