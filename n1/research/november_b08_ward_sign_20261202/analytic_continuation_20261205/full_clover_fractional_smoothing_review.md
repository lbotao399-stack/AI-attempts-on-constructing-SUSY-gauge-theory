# Independent review of the complete fractional-convolution bounds

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/overlap`.
This is an internal AI mathematical review. I did not derive the
fractional-convolution theorem or its mass-frame extension.

**Decision: accept the stated full one-link theorems and their scope.**
The complete two-arc Ward numerator and every score gate remain open.

Reviewed immutable bytes:

- `full_clover_fractional_smoothing.md`, SHA-256
  `edcebf61298b9b8a32864eebd359d0b99bab4a053ba5529b1b3b995c6781085f`.
- `check_full_clover_fractional_smoothing.py`, SHA-256
  `b68535ebd40d0fc8d55bbd15b22c74b4cd80b84aa84a5ece429340eb20f95e59`.

Instruction input: `35deed1870084fb8284d09dd254b9b13c4f57685`.
Physical-source input: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.
I read the complete proof and its checker, the uncertainty and original
smoothing notes, and the complete mass-frame proof with its distinct
review. I verified the three companion hashes quoted at the end of
the reviewed manuscript.

## 1. Complete spectrum and the operator commutator

The lower Bessel sum in equation (2) applies at every positive
half-integer spin: the number of indices at least `j` is at least
`j`, including nonintegral `j`. Concavity of `arsinh` gives the
factor one half in its second inequality. The next summand is bounded
by `arsinh((2j+2)/beta)`, and `2j+2<=6j` is valid for
`j>=1/2`. Thus the difference of the two square-root logarithms is
at most `6/sqrt(beta)`. The separate trivial-spin value is bounded
by `sqrt(2/beta)` and is included.

This scalar estimate really gives a full multiplication-operator
estimate. Conjugating the right generators by multiplication by the
complete fundamental matrix adds the constant fundamental generators.
The original Casimir commutes with every original generator and every
constant matrix, hence with the resulting total Casimir. The two
functional calculi therefore commute. On their complete joint spectrum
both allowed total spins occur; taking its supremum does not sum two
operator norms or discard either spin. Left multiplicities and all
spectator Hilbert spaces are retained.

The derivative of `exp(-s u^2)` is bounded in absolute value by
`sqrt(2s/exp(1))<=sqrt(s)`. Applying this scalar Lipschitz bound to
the commuting square-root logarithms proves equation (5). This does
not assume that arbitrary noncommuting selfadjoint operators satisfy
a scalar Lipschitz estimate. The inverse orientation also follows
directly from the identity

\[
[(K_e/\lambda_0)^s,U_e^{-1}]
=-U_e^{-1}[(K_e/\lambda_0)^s,U_e]U_e^{-1}.
\]

For the literal clover, the varied link belongs to exactly one leaf.
The three other complete leaves commute with its convolution. The
Pauli traces together with the scalar trace have squared norm one
half of the full matrix Hilbert--Schmidt squared norm. Keeping both
matrix columns and the original coefficient `-1/2` gives exactly
`(1/4)(1/2)(2)(6^2)=9`. Thus the three-color commutator constant in
equation (6) is three, with no lost color or column coordinate.

## 2. Survival and the direction of interpolation

Spectral Jensen gives equation (7) with the displayed lower direction.
The normalized first logarithmic moment after convolution decreases:
its derivative is minus twice the variance at positive `s`. The
exponential factor makes the differentiated moments finite; the limit
at zero uses only the assumed finite original first moment. This
justifies applying the uncertainty theorem at the new column with
the original moment in its denominator.

For the exponent in equation (10), direct substitution gives

\[
s\langle-\log(K_e/\lambda_0)\rangle\le1/2073600,
\qquad
9s/\beta\le
\frac{1}{16\{14400\langle-\log(K_e/\lambda_0)\rangle
[\beta+72\langle-\log(K_e/\lambda_0)\rangle]+288\}}.
\]

The surviving norm is therefore at least one half the inverse
square root of that denominator. For the complete daughter family,
Hölder bounds the intermediate squared norm **above** by the
`2s` power of the half-convolution squared norm times the
`1-2s` power of the initial squared norm. Combining that upper
bound with the new intermediate lower bound is the legitimate
direction for equation (14). The initial norm bound is four, so
the final base is sixteen times the uncertainty denominator.
The exact exponent magnitude is one plus 72 times that denominator
divided by `beta`, as displayed in equation (14). Expanding it
gives precisely both lines of equation (15).

## 3. The full mass-frame series

The independently reviewed mass-frame input gives the full
operator-valued Fourier coefficient bound
`886653 sqrt(2)/[r(r+1)]^3`. For a full spin-`r` multiplier,
every coupled spin is at distance at most `r` from the original
spin. At most `2r` adjacent half-steps therefore cost
`12r sqrt(s/beta)`. This is again the joint-Casimir supremum,
not a representation truncation.

Including the Fourier factor and every matrix entry gives exactly
the sum in equation (16). Its termwise rational majorant follows
from

\[
(2r)(2r+2)^3-(2r+1)^4
=16r^3+24r^2+8r-1\ge11.
\]

The full majorant telescopes to 384. Both the original Fourier series
and its commutator series converge absolutely in operator norm, so
the resulting commutator belongs to the complete inverse square
root. Its constant is

\[
384\cdot886653=340474752.
\]

No one-particle matrix dimension enters this calculation. All
other original coefficient and source spaces remain as tensor
factors. The product commutator with the complete three-color clover
has constant

\[
2\cdot340474752+3=680949507.
\]

The inverse mass metric supplies the lower factor `2/13` and the
upper squared norm eight. The exponent denominator in equation (22)
uses exactly

\[
208\cdot680949507^2=96447984065376954192.
\]

It makes the commutator at most one quarter of the mass-metric
uncertainty norm. Subtraction gives equation (25), with denominator
26. Interpolation with the upper squared norm eight then gives
the base 208 and the exponent coefficient
`104*680949507^2=48223992032688477096` in equation (26).
The moment-survival integer in equation (24) is also exact.

## 4. Physical scope and replay

The bounds are for one original link convolution, normalized only
by its original trivial eigenvalue. Multiplying by `lambda_0`
recovers the squared bound for its original half factor. The
moment substitution uses the corrected physical source input at the
same kinetic cut. It does not turn the complete one-particle
coefficient leg into the spatially contracted canonical CAR row.

The manuscript explicitly retains the missing polar-frame comparison,
all additional link convolutions, the two full thermal arcs, and the
other original Ward terms. No signed Pfaffian law is replaced by a
positive conditional density. I accept no statement of the original
negative Ward numerator, a critical witness, or a score increase.

I executed

```sh
python3 -I -B n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/check_full_clover_fractional_smoothing.py
```

It exited zero and reported **364 exact assertions passed**. I also
read the finite tensor multiplicity, Pauli normalization, interpolation
direction, and complete-series majorant checks. Those assertions
support their executed identities; the infinite-spectrum result rests
on the full analytic arguments reviewed above. No interacting gauge
quadrature or two-arc sign calculation was executed.

Signed: ChatGPT GPT-6 Astra Pro, `/root/overlap`.
