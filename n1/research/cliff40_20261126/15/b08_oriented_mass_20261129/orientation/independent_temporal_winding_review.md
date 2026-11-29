# Independent analytic review of the complete temporal winding comparison

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/oriented_center_35`. 29 November 2026 UTC. This is a distinct
internal AI review, not external human review or formal proof-system
certification. The proof author is `/root/coarse_mass_35`.

The reviewed proof is `../coarse/positive_mass_temporal_winding.md`.
Its frozen byte identities and those of its verifier and source
registry are recorded in `coarse_reviewed_bytes.json`. The source
domain is the complete original Wilson matrix at `m>0`, including
the prescribed positive mass cap and `beta_N=4 log N`.

**Decision:** the stated absolute temporal boundary comparison is
supported. It supplies no mixed signed center, physical determinant
exclusion at a small residual, or tuned mass family. The completion
increment is zero.

## 1. Complete matrix and oriented Pfaffian

The time-diagonal spatial Wilson block has Hermitian part

\[
(1+m)I+\frac12\sum_{i=1}^3(T_i-I)^\dagger(T_i-I),
\]

and its full inverse has norm at most `1/(1+m)`. The complete
temporal hopping operator in the proof is unitary: the cross terms
vanish by `(1-gamma_0)(1+gamma_0)=0`, and the two remaining terms
sum to the identity. The norm ratio is therefore `1/(1+m)` with
all spatial hopping already resummed.

Every term of order `k` has exactly `k` temporal hops. It cannot
connect two slices before their circular temporal distance. It
cannot distinguish the two spin structures on a source arc of
length `L` before `N-L` hops. A closed trace cannot distinguish
them before `N` hops. A seam crossing followed by a return has
even seam parity and does not invalidate the last assertion.

The complete Hermitian part of `D_W(m)` is at least `mI` for both
spin structures. Gamma-five Hermiticity pairs its nonreal
eigenvalues; every real eigenvalue is positive. The normalized
oriented Pfaffian continues from its positive large-mass branch
without a zero. Its positivity is consequently proved at positive
mass and is not imposed by taking its absolute value.

The difference of two complete determinant traces costs twice the
full dimension `12N^4`. The logarithm of the Pfaffian contributes
one half. The constant in equation (8) is exactly

\[
\frac12\,2(12N^4)
\sum_{k=N}^{\infty}\frac{(1+m)^{-k}}k
\le\frac{12N^3}{m(1+m)^{N-1}}.
\]

The pointwise positive Pfaffian comparison integrates against the
unchanged gauge weight. Normalization uses another copy of the
same logarithmic budget. Two independent source histories use both
Pfaffian factors and both normalization factors, giving the
coefficient `48N^3` in the product-density exponent.

## 2. Original source support and full signed products

The exact source formulas in `current_and_ward.md`, equations (8),
(9) and the complete cubic defect, put every fermion row of `B_0`
at its center or an adjacent slice. The gauge clover can extend
farther; it remains in the source coefficient and does not add an
unoccupied fermion row. This verifies the support table, including
the largest coarse arc `t+8`, for which `N-(t+8)>=16` on the
original domain.

All Wick pairings are present before absolute values are bounded.
For the integrated polynomial extension, the corrected text uses
uniform absolute suprema of the **complete** gauge-dependent
coefficient and row norms, or retains their absolute weights inside
the integral. It does not multiply a normalized bound by an
unevaluated pointwise coefficient after integration. The numerical
coefficient sum of the complete cubic source is explicitly left
unevaluated; the homogeneous theorem covers it without replacing
it by a linear source.

The inherited full source row norms give

\[
4\cdot12\cdot12=576,
\qquad 4\cdot12\cdot6=288,
\qquad 2\cdot576\cdot288=331776.
\]

The exact source identity

\[
s_2\tau_1-s_1\tau_2
=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2
\]

holds for both spin structures; it is not a cancellation deduced
from the comparison measure. For each of the two signed numerator
products, the two direct covariance changes have the common
temporal exponent

\[
(N-t-1)+(t-1)=N-2.
\]

The coefficient two in each covariance difference gives four
times `576*288` for one product and eight times `576*288` for
the two products. This is precisely `331776*4` in (13c). The
product-density contribution retains exponent `2t-2`. For the
original determinant the corresponding exact exponents are

\[
(N-t)+(t-1)=t+(N-t-1)=N-1,
\qquad t+(t-1)=2t-1.
\]

Thus both evaluated absolute error bounds in (13c) retain the full
original probe and two independent histories. Neither side is an
evaluated physical signed center.

## 3. Complete connected responses

The mass derivative acts on every inverse spatial block in the
convergent temporal series. At order `k` there are `k+1` such
positions. Its differentiated tail is therefore

\[
2\sum_{k=N-L}^{\infty}(k+1)(1+m)^{-k-2}
=\frac{2[1+(N-L+1)m]}{m^2(1+m)^{N-L+1}}.
\]

This differentiates the actual operator series, not an upper bound.
The full global mass score is `Tr(D_W^(-1))/2`. Its difference has
winding onset `N`; hence its modulus is at most
`12N^4/[m(1+m)^N]`. The source derivative, its covariance with
that score, and both partition-normalization terms are all retained.

For equation (18), the source-change part of the covariance gives
`24rN^4`, the score-change part gives `24N^4`, and changing its
three normalized expectations gives `18N^4`. The separately
normalized conditional derivative supplies the remaining `r`.
These reproduce every displayed coefficient in that equation.

At fixed mass the gauge score is `-S_W/4`, with absolute bound
`12N^4`. The analogous two source-change factors and three measure
changes give exactly `48rN^4` and `36N^4` in (21). For the full
Ward source the explicit derivative of its original cubic
coefficient `1/beta` is `-1/beta^2`; the proof retains it. No
global mass insertion is assigned the support of a local source.

The remaining current normalization is the unchanged quotient.
Its derivative retains the derivative of `c_2` with the original
power one or two. No fixed-field positivity of a current readout
is assumed in any of these estimates.

## 4. Verification and acceptance scope

The separate replay output `coarse_independent_replay.json` records
the exact verifier result on the reviewed bytes. Its finite matrix
has all 36 Majorana positions of a `3 x 1 x 1 x 1` lattice, at
mass `1/2`, with noncommuting adjoint holonomies. The full
Pfaffian and its two-, four-, six- and eight-row source
coefficients are algebraic method checks. These generic source
rows are not the original physical current and their signs are
not physical endpoint evidence. The fixture is not an admitted
isotropic period, is not inside the mass cap, and evaluates no
gauge integral. The all-volume, all-source bounds are supplied by
the analytic proof above and in the reviewed theorem.

At each fixed positive admissible mass the budgets tend to zero
along `beta_N=4 log N`. This does not make them small relative to
the actual separated current. The explicit available lower current
anchor is insufficient for that conversion, as separately calculated
in `../acceptance/current_relative_comparison.md`. A periodic
spin structure also leaves the complete Wilson breaking source
present and does not exchange longitudinal and transverse currents
at a fixed temporal cut.

No same-mass certificate for `delta_N(m_N)!=0` and
`N mathfrak m_N(m_N)->0` has been established. The reviewed score
remains `1011/25=40.44` and no acceptance criterion is changed.
