# Matched leading symbols and a surviving complete-density coefficient

29 November 2026, America/New_York. Human owner: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_relative`.
Task `cliff40-15`, Issue 149, PR 166. Immutable scientific input:
`6e6b8a885167a7d4005d531344b4b8f713c34380`.

**Scope.** This is an exact calculation for the original complete
operator. At the displayed covector, the leading electric-current
symbol and the order-two remainder symbol both vanish. A particular
order-one coefficient of the complete remainder, defined with its
explicitly bounded Bessel-tail terms retained, nevertheless survives.
This is not a bound, lower or upper, for its separated thermal norm.
It neither excludes a direct relative estimate nor earns additional
credit. The full physical measure and original current remain intact.

The author found the checkerboard covector and the exact full-density
coherent coefficient. `/root` and the author independently observed
that its transverse color derivative is killed by the score's diagonal
and longitudinal contractions; that coanalysis is acknowledged here.
A separate nonauthor review is required before acceptance.

## 1. Extracting only the commuting kinetic factors

Every Haar derivative and every one-bond kinetic score commutes with
the complete `K^(1/2)`. Thus equation (10) of [1] has exactly the
outer factors `T^(1/2) K^(1/2)` and `K^(1/2) T^(1/2)`, with middle

\[
\begin{aligned}
&\frac2{\beta^2}\sum_{x,i,j,k,\ell}
(\gamma_0\gamma_i)_{ab}\epsilon_{k\ell j}
\left(
L_e^k[vF_m^{\mathrm{can}}[\lambda_b^j(x)]]L_e^\ell
-R_b^k[vF_m^{\mathrm{can}}[\lambda_b^j(x)]]R_b^\ell
\right)\\
&-\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Bigl[
\left(\partial_\beta^{(e)}\log K-\partial_\beta\log\lambda_0\right)
vF_m^{\mathrm{can}}[\lambda_b^j(x)]L_e^j
+L_e^jvF_m^{\mathrm{can}}[\lambda_b^j(x)]
\left(\partial_\beta^{(e)}\log K-\partial_\beta\log\lambda_0\right)\\
&\hspace{13mm}
+\left(\partial_\beta^{(b)}\log K-\partial_\beta\log\lambda_0\right)
vF_m^{\mathrm{can}}[\lambda_b^j(x)]R_b^j
+R_b^jvF_m^{\mathrm{can}}[\lambda_b^j(x)]
\left(\partial_\beta^{(b)}\log K-\partial_\beta\log\lambda_0\right)
\Bigr].
\end{aligned}
\tag{1}
\]

The same factors enclose the complete current middle

\[
vF_m^{\mathrm{can}}\!\left[\sum_x\chi_a^B(x)\right]
+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{L_e^j+R_b^j,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\}.
\tag{2}
\]

No inverse kinetic operator is applied to a thermal vector in making
these identities. The extraction is factor composition on the original
smooth core. In particular, (1) is not a replacement of the source by
one of its scalar coefficients.

## 2. Exact kinetic order from the positive Bessel series

For a full one-link representation with highest weight `n-1`, the
original kinetic eigenvalue is `2 exp(-beta) I_n(beta)/beta`, where
`n=1,2,...`. The recurrence and positive power series give

\[
\begin{aligned}
&\partial_\beta\log I_n(\beta)
=\frac n\beta+\frac{I_{n+1}(\beta)}{I_n(\beta)},\\
&I_n(\beta)=\frac{(\beta/2)^n}{n!}
\sum_{r=0}^{\infty}
\frac{(\beta^2/4)^r n!}{r!(n+r)!},\\
&0<\frac{I_{n+1}(\beta)}{I_n(\beta)}
\le\frac{\beta}{2(n+1)}.
\end{aligned}
\tag{3}
\]

For the last inequality, the ratio of each normalized coefficient in
the `n+1` series to the corresponding coefficient in the `n` series
is exactly `(n+1)/(n+1+r)`, between zero and one. The positive weighted
sum preserves that inequality. Thus the centered score is exactly

\[
\frac n\beta-\frac{I_1'(\beta)}{I_1(\beta)}
+\frac{I_{n+1}(\beta)}{I_n(\beta)}.
\tag{4}
\]

The first term is the spectral square root
`sqrt(I-4 sum_j (L_e^j)^2)/beta`. The last term gains one derivative
in the invariant Sobolev scale: multiplying it by `n+1` has norm at
most `beta/2`, by (3). This conclusion retains every representation.

The classical square-root assertion used here follows from Burak,
section 4, Theorem 1 [4]. Its hypotheses hold on the single original
SU(2) link: the manifold is compact and has no boundary; Haar density
is smooth and positive; `I-4 sum_j(L_e^j)^2` is a smooth elliptic
differential operator of order two with positive principal symbol;
its spectrum is `n^2>=1`, so zero is a resolvent point and the negative
axis avoids both its principal range and spectrum. At the power
one half, the theorem gives the classical order-one operator and its
symbol expansion. The positive spectral branch agrees with (4).

Use exponential coordinates at the identity of each original SU(2)
link, with cotangent entries `xi_e^j`. They are coordinates of a test
covector, not replacement fields. The symbols used below are one-link
symbols where that link's cotangent is nonzero, followed by the
common-frequency test specified after (6). No global isotropic symbol
assertion at a partial-zero covector is made. Each skew Haar derivative has first
symbol `i xi_e^j`. The bi-invariant metric has zero first derivative
at this origin. Consequently the square root in (4) has order-one
symbol `2|xi_e|/beta` and order-zero symbol zero there, before the
displayed constant `-I_1'/I_1` is added. Before division by `beta`,
the order-one term of the square root squares to `4|xi_e|^2`.
The order-one term of its square is twice that positive root times
the unknown order-zero term, with the symbol-composition derivative.
The order-one symbol of the Casimir and the first derivatives of its
metric are both zero in these coordinates, so that unknown term is
zero. No expansion in the physical coupling is made.

The Bessel-tail words are retained as bounded operators throughout
this symbol calculation. On every one-link representation,

\[
\frac{I_{n+1}(\beta)}{I_n(\beta)}\,
\frac{\sqrt{n^2-1}}2\le\frac\beta4.
\tag{4a}
\]

Thus the tail times a Haar derivative is bounded, and the tail
commutes with that derivative. In a tail/source/Haar word, commute
the right Haar across the smooth complete source; the extra term
is its smooth full source derivative. In the reversed word commute
the left Haar across that same source. Every resulting term is
bounded at fixed finite `N,beta,m`, on the complete Fock and gauge
space. This also holds in each invariant Sobolev norm, since the
tail is spectral and the source and its derivative are smooth
multipliers. Their positive-order symbols are therefore not part
of the classical order-two and order-one terms computed below.
No pointwise bound on an oscillatory output follows from this
boundedness, and none is used.

It follows that the order-two symbol of (1) is exactly

\[
-\frac{4\mathrm i}{\beta^2}
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
\left(|\xi_e|\xi_e^j+|\xi_b|\xi_b^j\right).
\tag{5}
\]

The epsilon term has zero order-two symbol at every covector because
its two cotangent entries are symmetric in `k,ell`.

## 3. A nonzero horizontal covector with matched leading cancellation

For even `N`, including every `N` divisible by six with `N>=36`, set
all spatial link values to the identity for this local calculation.
Choose the covector

\[
\xi_{(x,1)}^3=(-1)^{x_1+x_2+x_3},\qquad
\xi_{(x,2)}^3=-(-1)^{x_1+x_2+x_3},
\tag{6}
\]

with its remaining entries zero. Periodicity of (6) uses even `N`.
For precision, the common-frequency test is a smooth function of all
links in directions one and two, equal near the identity to
`exp(i rho sum_(e,j) xi_e^j theta_e^j)`, with fixed cutoffs equal to
one there. The real number `rho` is a frequency used only to read
these local coefficients; it is not a physical parameter. The input
function is exactly constant in every direction-three link. The
terms called order two and order one are the corresponding
coefficients of the classical part in this common frequency, with
the Bessel-tail words retained as the bounded remainder of (4a).
This specifies an operator-order statement, not a pointwise limit
of the full operator applied to this test. Each nonconstant one-link
phase has `|xi_e|=1`, so the one-link square-root calculation applies
away from its zero cotangent.
For each original endpoint derivative,

\[
\xi_{(x,i)}^j+\xi_{(x-e_i,i)}^j=0.
\tag{7}
\]

The symbol of the infinitesimal gauge orbit at each site is also zero:

\[
\sum_i\left(\xi_{(x,i)}^j-\xi_{(x-e_i,i)}^j\right)
=2\sum_i\xi_{(x,i)}^j=0.
\tag{8}
\]

This checks the original Gauss direction, whose gauge derivative is
the outgoing left derivative minus the incoming right derivative.
The fermion generator is of differential order zero and does not alter
(8). The identity configuration has a gauge stabilizer; (8) is only
the stated cotangent calculation, not an assumption that its gauge
quotient is a regular manifold.

Every spatial clover vanishes at the displayed link value. Equation
(7) kills the order-one symbol of (2). It also kills (5), since the
two norms in each parenthesis in (5) are equal. Thus the leading
degeneracy is matched; it does not by itself obstruct a direct
relative estimate.

## 4. Exact full-density matrix coefficient

Let `|full>` be the normalized state in which every one of the original
`6N^3` canonical fermion modes is occupied. It is a test state in the
full Fock space. The original canonical density is, exactly,

\[
F_m^{\mathrm{can}}
=\exp\!\left(-\tfrac12 c^T A_{\mathrm{can}}c\right)
\det B_m\,\Gamma(B_m^{-1})
\exp\!\left(-\tfrac12 c^\dagger A_{\mathrm{can}}^\dagger
(c^\dagger)^T\right),
\tag{9}
\]

where `Gamma` is the complete exterior-power operator of [2], and
the inherited matrices are

\[
B_m=(m+4)I-\tfrac12\sum_i(T_i+T_i^\dagger),\qquad
A_{\mathrm{can}}=\tfrac{\mathrm i}{2}
\sum_i(\epsilon\sigma_i)(T_i-T_i^\dagger).
\tag{10}
\]

Here `T_i` in (10) are the original spatial adjoint shifts, not the
color generators. The two canonical spinor positions stay open;
`b` below denotes either annihilation position in the original source
dictionary and `a` remains the full output spinor.

Between any two states with exactly one unoccupied mode, the full
matrix (9) has coefficient `B_m^T`. Indeed its right pairing factor
cannot create two fermions in such a state; its left pairing factors
with positive degree cannot return to that occupation. The middle
coefficient is exactly
`det(B_m) det(B_m^{-1}) (B_m^{-1})^{-T}=B_m^T`.
This evaluates a coefficient of (9); no Fock states or terms are
removed from the operator.

Choose `x` with even `x_1+x_2+x_3`. Take the ket and bra-test vector

\[
c_{x+e_1,1,b}|\mathrm{full}\rangle,
\qquad
c_{x,1,b}c_{x,3,b}|\mathrm{full}\rangle.
\tag{11}
\]

Their norms are one, with the displayed annihilator order fixing the
sign. Between these vectors, the full annihilator source
`vF_m^{can}[lambda_b^j(x)]=v c_{x,j,b}F_m^{can}` has the following
three color coefficients at the identity:

\[
j=1:\quad0,\qquad j=2:\quad0,\qquad j=3:\quad\frac12.
\tag{12}
\]

For `j=1` the coefficient before evaluation is
`-v(Ad U_(x,1)^(-1))_(1,3)/2`; for `j=3` it is
`+v(Ad U_(x,1)^(-1))_(1,1)/2`. These formulas follow directly from
(10), including the minus sign obtained by reversing the two
annihilators for the color-three source. The color-two coefficient
is identically zero on this matrix element.

All spatial plaquette derivatives of `v` vanish at the identity.
Using `([T_k,T_h])^u=epsilon_(k h u)`, the only nonzero first source
derivative in this coefficient is therefore

\[
\left\langle\mathrm{full}\right|
c_{x,3,b}^\dagger c_{x,1,b}^\dagger
\left[L_{(x,1)}^2,vF_m^{\mathrm{can}}[\lambda_b^1(x)]\right]
c_{x+e_1,1,b}\left|\mathrm{full}\right\rangle
=\frac12.
\tag{13}
\]

Every incoming derivative is zero on this coefficient. Every other
spatial direction is zero because the corresponding shift cannot
connect the distinct sites `x+e_1` and `x`; `N>=36` ensures those
neighbors are distinct. The entire creator-source family is also
accounted for. A creator can act on the ket in (11) only by filling
its sole unoccupied mode. The coefficient of the subsequent complete
density between `|full>` and the bra in (11) is an entry of
`-A_can` with both modes at the same spatial site. That entry and all
its link derivatives are identically zero in (10). Hence no omitted
creator coefficient can cancel (13).

## 5. The surviving order-one term of the complete remainder

The exact Haar brackets reduce the epsilon expression, before any
symbol is taken, to

\[
\begin{aligned}
&\sum_{j,k,\ell}\epsilon_{k\ell j}
\left(L_e^k[vF_m^{\mathrm{can}}[\lambda_b^j(x)]]L_e^\ell
-R_b^k[vF_m^{\mathrm{can}}[\lambda_b^j(x)]]R_b^\ell\right)\\
&=-\sum_jvF_m^{\mathrm{can}}[\lambda_b^j(x)](L_e^j+R_b^j)\\
&\quad+\sum_{j,k,\ell}\epsilon_{k\ell j}
\left([L_e^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]L_e^\ell
-[R_b^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]R_b^\ell\right).
\end{aligned}
\tag{14}
\]

At (6), the first line on the right has zero first symbol. Equations
(11)--(13) leave only `i=1, j=1, k=2, ell=3` in the second line.
Since `epsilon_(231)=1`, its complete contribution, with the
coefficient in (1), is

\[
\boxed{\frac{2}{\beta^2}\,
(\gamma_0\gamma_1)_{ab}\,
\frac12\,\mathrm i
=\frac{\mathrm i}{\beta^2}(\gamma_0\gamma_1)_{ab}.}
\tag{15}
\]

The score terms do not cancel this order-one coefficient. To check
this in the same left symbol convention, compose their order-one
radial symbol `2|xi|/beta` with multiplication by the complete source
and the symbol `i xi^j`. The derivative contributions in the two
original orders are exactly

\[
\frac2\beta\left(
\sum_{j,k}\frac{\xi^j\xi^k}{|\xi|}
[L^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]
+|\xi|\sum_j[L^j,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]
\right)
\tag{16}
\]

on an outgoing bond; the incoming formula has `R` in place of `L`.
The other possible coordinate derivative differentiates the coefficient
of that Haar vector field. In exponential coordinates its linear term
is an antisymmetric structure constant; the radial score contracts it
with two equal cotangent vectors, giving
`sum_(k,ell) epsilon_(k j ell) xi^k xi^ell=0`. Thus it adds no
order-one term to (16).
For (13), the only derivative has `j=1,k=2`. It appears in neither
the diagonal sum nor the longitudinal sum of (16), because (6) has
only color-three cotangent entries. On a direction-three link the
rightmost Haar derivative annihilates the test function exactly.
The rightmost centered score also annihilates it exactly, because
the constant one-link function has `n=1` and score zero in (4).
Thus both original score orders and the two-sided epsilon order
vanish on that input for each direction-three link, even though the
complete intervening density still depends on it. Formula (16) is
never used at a zero cotangent. The constant order-zero part in (4)
multiplies (7), and is zero. The last term of (4), after one Haar
derivative, is of order at most zero by (3). The normal-coordinate
square-root argument after (4) accounts for the remaining possible
order-zero score symbol. Thus (15) is the order-one coefficient of
the full middle remainder (1) with its Bessel-tail words retained
as the bounded terms just proved, not merely its epsilon summand.
It is not asserted to be a pointwise high-frequency limit of those
bounded terms.

All four output spinor positions remain: the displayed column of
`gamma_0 gamma_1` has squared norm one. In particular (15) is nonzero
for either original annihilation spinor position. The result is
uniform in the stated real mass interval, since the off-site entries
and derivatives of (10) used here do not contain `m`.

## 6. What this does and does not settle

The leading cancellation alone does not eliminate the complete
fermion-density derivative. Equations (13)--(16) provide an exact
surviving coefficient to be handled in a proposed relative proof.
The chosen bra and ket are full-kinematic coefficient tests; they
are not asserted to be physical states. Equation (8) is explicitly
separate from that assertion.

The original question concerns the full mark between
`T^((t-2)/2)` and `T^((N-t-2)/2)`, compared with

\[
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}
T^{(N-t-2)/2}\right\|_2^2=N^3Z_Nc_2(N/3),\qquad t=N/3.
\tag{17}
\]

Neither the nonzero local coefficient (15) nor the shared leading
zero gives a lower or upper bound for that ratio. Both original
thermal arcs, the signed fermion source and electric/magnetic
interference still have to be treated. This calculation does not
alter the original physical operator, source, mass interval, ledger,
criteria or assessments. The supported score stays `40.44`.

`verify_checkerboard_source_symbol.py` checks the termwise Bessel
coefficient comparison, the exact canonical signs on the full
`6*36^3`-mode occupation labels, every color contraction, and the
checkerboard/Gauss sums. It is not a numerical lattice integral,
an analytic certification of pseudodifferential calculus or a proof
of the missing thermal comparison.

## Immutable dependencies

1. [Complete ordered remainder](../../b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md),
   Git blob `be63bd3cc749541b5d29a4d3d38b32f8adb5a915`, equations
   (9)--(11), all original orders and thermal powers.
2. `b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md`,
   Git blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`, equations
   (1)--(3), (8), complete Gaussian density and coherent source map.
3. [Exact kinetic placement](../../b08_current_transport_20261129/exact_kinetic_placement.md),
   Git blob `e28de0d620e754a6f6b657abe6eea04a14abf6ca`, complete
   canonical normalization, Lie signs and both coherent orders.
4. Tamar Burak, [Fractional powers of elliptic differential operators](https://www.numdam.org/item/ASNSP_1968_3_22_1_113_0.pdf),
   *Annali della Scuola Normale Superiore di Pisa*, series 3,
   volume 22 (1968), pp. 113--132; section 4, Theorem 1,
   pp. 124--126. The theorem was retrieved and its hypotheses checked
   for the positive one-link differential operator, not for a
   degenerate operator on the whole product.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/signed_relative`.
