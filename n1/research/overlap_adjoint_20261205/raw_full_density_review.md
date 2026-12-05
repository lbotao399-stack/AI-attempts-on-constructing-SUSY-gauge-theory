# Internal AI review of the complete microscopic source-density bound

Reviewer: GPT-6 Astra Pro, distinct agent `/root/overlap_measure`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`; task #305.

Reviewed `raw_full_density.md` SHA-256:
`8c59c24df1d8252fb0d2b86dd552131f5c1343aba7267ed3c0c0caff441d19fa`.
This pin includes its final Section 5, uniformity for `0<=m<=1`.

This is a distinct internal AI analytic review of `raw_full_density.md`,
authored by `/root/overlap_sources`. The reviewer authored some of its
explicit input lemmas, including the finite measure and spectral mass
polynomial, but did not author the source-density result. This is not
external human refereeing, formal verification or an independent numerical
implementation. No additional numerical testing is asserted.

## 1. Complete coefficients and signs

The note consistently treats the source variables as anticommuting with
both other sources and the physical Grassmann variables. The even factors
`eta_i lambda_i` commute with one another. Reordering a product of `k`
chosen factors to put all sources first gives exactly `k(k-1)/2`
transpositions. Integrating the remaining physical monomial then contributes
the complement permutation sign. Therefore the coefficient is exactly

\[
(-1)^{k(k-1)/2}\epsilon(I,I^c)
\operatorname{Pf}[(C\,\mathrm{overlap}_U)_{I^c}].
\]

Odd degrees vanish because the residual Gaussian has only even degree and
the complete number of variables is even. Taking the complement permutes
the even subsets. All prefactors have absolute value one, so this operation
is an isometry of the complete coefficient space. At top degree the
Pfaffian is empty and the source sign is
`(-1)^(12|Lambda|(12|Lambda|-1)/2)=(-1)^(6|Lambda|)=1`.
The vacuum component is the original oriented Pfaffian. This verifies the
entire hierarchy, including kernel-saturated coefficients, without
pointwise inverse or vacuum division.

## 2. Skew congruence and exterior norm

The constructive unitary-congruence proof is correct for a general complex
skew matrix. From `A^T=-A` one has `A^dagger=-conjugate(A)`. Conjugating
`AA^dagger u=sigma^2 u` gives
`A^dagger A conjugate(u)=sigma^2 conjugate(u)`. Consequently the proposed
`v=-A conjugate(u)/sigma` has unit norm, is perpendicular to `u`, and obeys

\[
A\overline u=-\sigma v,\qquad A\overline v=\sigma u.
\]

Skewness shows that the orthogonal complement of the pair is invariant
under `z -> A conjugate(z)`. Iteration gives a full basis, including zero
blocks, rather than discarding kernel coordinates. Its block transformation
is `Q^dagger A conjugate(Q)`; this is exactly the quadratic-form congruence
for the unitary coordinate change `lambda=conjugate(Q)xi`.

Cauchy-Binet verifies that the induced transformation is unitary on every
exterior degree. The coefficient norm can therefore be computed in the
skew-block coordinates. The product expansion gives

\[
\left\|e^{\lambda^TA\lambda/2}\right\|^2
=\prod_{j=1}^{6|\Lambda|}(1+\sigma_j^2).
\]

There are `6|Lambda|` blocks, not `12|Lambda|`: each singular value in the
block list occurs twice in the complete matrix. With unitary `C` and
`||overlap||<=1`, the squared norm is at most `2^(6|Lambda|)` and the norm
is at most `2^(3|Lambda|)`. These multiplicities and the square-root step
are correct. They concern the coefficient norm, not the definition of a
fermion determinant or its sign.

## 3. Gauge factors and the combined normalization expense

Cauchy-Schwarz with normalized Haar measure gives
`w(U)<=w(1)<=exp(-2)`, because the bump is between zero and `exp(-1)`.
For `beta>=0`, the Wilson factor is at most `exp(beta)` per plaquette.
All `6|Lambda|` plaquettes therefore contribute at most
`exp[(6beta-12)|Lambda|]`. Multiplying by the complete source-vector norm
produces the raw bound with exponent `(6beta-12+3log2)|Lambda|`.

The denominator is the genuine unsquared massless vacuum integral. Using
its lower bound `exp(-E|Lambda|)` multiplies the upper bound by
`exp(E|Lambda|)`. Expanding the sum gives exactly

\[
\left(21-\frac{12}{N_0}\right)\log2
+10\log24+18\log960+4-12\log\delta
+\frac{3\beta}{960^2}.
\]

In particular the surviving Wilson term is positive, with coefficient
`3/960^2`; it is not silently cancelled. The displayed expense is
nonnegative on the specified domain. Integration against probability Haar
measure preserves the pointwise coefficient-norm bound by the triangle
inequality. Pairing with a bounded gauge-dependent dual coefficient vector
is bounded by its uniform dual norm times the same exponential.

This argument never divides by a background-dependent zero Pfaffian. The
reference measure is product Haar and the numerator is the full weighted
source polynomial. The fact that the vacuum weight is nonnegative does
not justify deleting a topological or saturated source sector, and none
is deleted here.

## 4. Uniformity on the finite mass interval

For the stated interval `0<=m<=1`, the same proof applies to the complete
source polynomial with `D_m=m+(1-m)D` because

\[
\|D_m\|\le m+(1-m)\|D\|\le1.
\]

The full Gaussian source norm and gauge upper bounds are unchanged. The
spectral mass theorem gives the actual integrated inequality `Z_m>=Z_0`,
so the same denominator lower bound applies. Thus the complete normalized
source-density bound is uniform for all masses in `[0,1]`, including the
massless endpoint, at each stated finite lattice.

This mass-uniform result pays an explicit exponential in the total volume
and an increasing temporal-size expense. It does not contradict the
fixed-background `m^(-4)` saturated-source pole, nor replace the separate
volume-independent positive-mass Gram estimate. The pointwise source
polynomial, rather than a vacuum-divided covariance, is what has the
finite mass-uniform norm here.

## 5. Decision and limits

**Accept** the complete microscopic coefficient norm, the gauge-weighted
raw bound, the normalized exponential bound, and its `[0,1]` mass
uniformity, at the explicit finite-regulator scope.

The bound retains every grade and all original coordinates. It does not
identify its microscopic norm with a donor blocked Fock norm, construct a
source transport or generated-interaction map, compare the actual density
to a heat density, or control the prices on arbitrarily many common RG
steps. The dependence through `delta<=sin(pi/N_0)/64` remains explicit,
and the total-volume exponential is not a volume-independent normalized
local-source bound. No reflection-positivity, physical mass-protection,
continuum or scientific-score conclusion is accepted by this review.
