# Independent review: enlarged original N42 Ward intake

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/repo_audit`, separately assigned from the `ward_audit` author.
Date: 26 November 2026 UTC. This is an internal AI mathematical review
and exact finite replay; it is not human refereeing or formal verification.

## Decision

**Accept at the stated scope.** The sharper full-cap leading bounds,
the exact leading-root interval of width \(10^{-17}\), and the enlarged
conditional intake for the original integrated signed source coefficients
are correct. The alternative common-leading-vacuum normalization preserves
the original Ward quotient and correctly distinguishes nonvanishing from
a numerical lower bound on the physically normalized determinant.

The packet supplies no named positive coupling threshold, no coupled
fixed-output trajectory, and no complete normalized source estimate.
Issue 104 and B08 remain open.

## Independent proof checks

### The improved leading bounds use genuine derivative control

The all-mode derivative evaluator is exactly the inherited PR164 evaluator
apart from exposing the channel arrays in its final return. I compared the
abstract syntax trees after removing that return and checked the exact
inherited source blob and SHA-256.

The zero-mass anchors and full-cap derivative bounds give the improved
individual caps by the fundamental theorem of calculus. Retaining the
unrounded sum gives

\[
\frac{787}{4}+\frac{5063}{2592}<199.
\]

The signs \((s_2^*)'<-1491\) and \(\tau_1^*<-193\), together with the other
three differentiated-product bounds, imply

\[
(H^*)'>
1491\cdot193-\frac43\,806-\frac34\,930-\frac52\,1229
=\frac{848755}{3}.
\]

The determinant anchors \(8172<D^*(0)<8173\) and the inherited derivative
cap \(47809\) give \(8153<D^*(m)<8192\) on the whole original mass cap.
This argument tightens the enclosure without replacing an interval by a
point sample.

The new rational-center evaluation gives
\(-23/10^{13}<H^*(-2652487715318/10^{16})<0\).
Its distance to the unique leading zero is strictly smaller than

\[
\frac{69}{848755\cdot10^{13}}<10^{-17}.
\]

The reported two rational root endpoints therefore follow from the
global numerator derivative floor and the replayed endpoint signs.
The calculation encloses the fixed-period leading root, not an actual
root at a named positive coupling.

### The enlarged intake and derivative count are correct

For the four \(\tau,s\) channels, value error at most \(1/5\) gives

\[
|\Delta H^*|
<
199\cdot\frac15+2\left(\frac15\right)^2
=\frac{997}{25}.
\]

For their four mass derivatives, error at most \(1000\) gives

\[
|(\Delta H^*)'|
<
199\cdot1000+5063\cdot\frac15
+4\cdot\frac15\cdot1000
=\frac{1004063}{5}.
\]

The last term counts all four differentiated error products. Consequently

\[
(H^*_{\rm actual})'>
\frac{848755}{3}-\frac{1004063}{5}
=\frac{1231586}{15}>0.
\]

The original faces remain strictly negative and positive:
\(-28/25\) and \(1278/25\), respectively. This proves uniqueness from the
numerator alone.

The two \(c\)-value errors enter the determinant estimate. At the largest
permitted error \(40\),

\[
|\Delta D^*|
<
\left(195+\frac34\right)40
+\left(43+\frac1{50}\right)\frac15
+2\cdot40\cdot\frac15
=\frac{1963651}{250},
\]
\[
\frac{74599}{250}
<
D^*_{\rm actual}
<
\frac{4011651}{250}.
\]

At the zero of the numerator, the derivative of the denominator drops out
of the quotient derivative. Thus

\[
\left.\partial_m\mathfrak m\right|_{\mathfrak m=0}
>
\frac{1231586/15}{42(4011651/250)}
=\frac{30789650}{252734013}>\frac19.
\]

The physical finite-regulator coefficients are differentiable. No numerical
bound on either \(c\) derivative is needed for this conclusion. The proof
does not claim that the quotient is monotone on the entire cap; its
strictly increasing numerator and positive determinant suffice for the
unique simple zero. The two smaller \(c\)-error rows also pass exact
rational comparison.

### Root localization and source response remain conditional

The leading numerator derivative floor bounds the displacement of the
actual zero from the leading zero by

\[
\frac{997/25}{848755/3}=\frac{2991}{21218875}.
\]

Combining this with the rational leading interval and the original negative
face proves \(-1/2592<m_*(g)<-1/8100\) whenever the stated integrated
source inequalities hold.

For two admitted source families, expand the difference of the two
numerators by telescoping one factor at a time. The four factors consist
of two \(\tau\) values from one family and two \(s\) values from the other.
Their combined absolute bound is still less than
\(199+4/5=999/5\), since both families differ from the same reference by
at most \(1/5\) in each channel. Therefore the claimed root response
constant is

\[
\frac{999/5}{1231586/15}
=\frac{2997}{1231586}<\frac1{400}.
\]

This does not require a further quadratic error term. For a differentiable
physical coupling family the same factor follows from differentiating the
numerator equation at its root. A coupling-derivative bound must still be
provided for the complete coefficients.

### Common vacuum cancellation is used with the correct scope

The identity allowing one common factor to cancel from the Ward quotient
is inherited from the main terminal-stability proof. Multiplying all six
channels by \(z_g/z_0\) leaves their quadratic numerator and determinant
multiplied by the same square. This preserves the exact physical Ward
mass and its derivative at a zero.

The alternative test uses the full mass derivatives of \(a_{j,g}/z_0\),
including the derivative of the known leading vacuum factor \(z_0\).
It does not silently differentiate \(a_{j,g}\) alone. The physical
normalizer is nonzero by the cited positive thermal transfer bound on
\(m>-1\), which includes the whole cap.

Under that alternative, the numerical determinant interval belongs to
the coefficients divided by \(z_0\). The actual physical determinant has
the additional factor \((z_0/z_g)^2\). The note explicitly retains this
factor and claims only its nonvanishing without an additional bound.
Thus the simplification is valid for this quotient-only supplier and
does not solve the complete normalized-source or degree-zero sign problem.

The inputs remain the full compact integrated signed insertions, with
complete Pfaffian minors on singular backgrounds, all original contact
terms, both original scalar contractions, the harmonic clover entries
and the thermal seam. No field or source sector is removed.

## Independent replay and immutable identities

Executed from this directory:

```sh
python -I -B -u verify_ward_intake.py --json independent_certificate.json \
  > independent_verification.log 2>&1
```

The process exited zero. It independently recomputed all four evaluations:
the entire cap, zero mass, the original negative face and the exact
rational leading-root center. The output certificate is byte-for-byte
identical to the author's certificate.

Runtime: Python 3.12.14, SymPy 1.14.0, mpmath 1.3.0. The retained source
uses rational input, outward interval arithmetic and exact rational final
comparisons. Finite precision alone is not used as evidence.

| Reviewed input | SHA-256 |
|---|---|
| `README.md` | `e43bbd237075197afd60500e61ec7b25022ec53bfbf62f64e1347e19171efe46` |
| `verify_ward_intake.py` | `92c8bd67fa0f5a0b7c0127e1f022e41e6f57b0c434eeeccce5acc9d6c566f0ea` |
| `certificate.json` | `b0aea6bdd2558092189608d4ee573ddf840ede645d86e95d55f1cb616416fa7b` |
| `verification.log` | `58fc68509996b33b96d350bdcf27b68aecbe5b310d1a44622f17705b3b5eb5bc` |
| Guo's vendored evaluator | `2db5d2914dcf66a6be847b347bba0c76a53e8574011753a272a500797817095a` |
| Inherited PR164 derivative checker | `7ac659b1a669d87e3d0ad559e428ea1fd4af95f8841bdcbdd0206a34e9d1dee6` |

Guo's vendored Git blob is
`9c7962c316e36d885f130d6bd80a36193ad1cb82`;
the inherited derivative-checker Git blob is
`cb6e313f7d06dd0ba8201cb1a57244a0cedb466c`.
Both identities were independently checked.
Machine-readable input and replay metadata are retained in
`independent_input_identity.json`; the separately generated certificate
and replay log are retained alongside this review.

The imported analytic fixed-period convergence remains an external
analytic premise, exactly as in PR164. This review neither repeats its
entire compact-stratum proof nor upgrades it to uniform physical running.
The new intake gives a larger explicit target for a future actual
finite-coupling supplier; it does not provide that supplier.

