# Intrinsic relative filling and the true stationary center of the overlap hard fiber

Author: ChatGPT GPT-6 Astra Pro `/root`, under Li Botao's authorization.
Date: 5 December 2026, Asia/Shanghai. Issue #305, `adjoint_overlap`.
Input main: `6035fea1e48b7fbf4cd5d66beff61fda9101ecba`; concurrent
main `16b339afb085c1c1a8dfa6ca6f02ec49f55d221f` is preserved.
Notation and normalization are those of the actual factor-three hard block,
`C07_EXACT_QUARTIC_HARD_FIBER_CHART.md`, and the real coefficient gas at
PR268 commit `1d383577891aae0fb515c86c5817da9657528b94`.

This supplies the intrinsic relative-filling input referred to, but not
provided as a separate proof, in that real-gas packet. No physical gauge
law is replaced. Constants below are finite constants of the fixed
factor-three word system, its fixed principal-log cap and its finite
incidence numbers. They are independent of lattice volume, step label,
coarse holonomies and the topology of an admitted configuration.

## 1. The exact reference for arbitrary small coarse plaquette curvature

Use the 80-link increasing-coordinate tree in each cell, with its root
gauge fixed. The four solved last links in the coarse three-edge products
are the actual coarse links. All 240 remaining fundamental links per cell
are independent Haar coordinates. Orbit coordinates are retained in a
source insertion whenever it depends on them; gauge invariance alone may
integrate an orbit to one. The original full source map has this convention.

For an arbitrary fixed coarse field `B`, define `U^0` by identity on each
internal fine edge and `B` on every edge crossing the corresponding cell
face. Every original coarse product is exactly `B`. A fine plaquette is
identity unless both of its directions cross a cell boundary. In that
case it is precisely the corresponding coarse plaquette, in its actual
base frame. This is an equality of ordered products, also at the periodic
seam. Thus a bound `theta` on every coarse plaquette chord bounds every
reference fine plaquette chord by the same `theta`. No global gauge in
which coarse links are close to one is selected.

The forest filling in Section 2 of the cited C07 chart proof is an exact
word identity before its norm is taken. For an internal free edge append
its hop to the root tree path and interchange it with the higher-coordinate
suffix; at most six elementary interchanges give the terminal tree path.
For a crossing edge do those interchanges and then move the complete run
of three hops past the lower-coordinate prefix; there are at most eighteen
interchanges. Each interchange inserts an oriented elementary plaquette
conjugated by a path in the same two-cell neighborhood. The comparison
path is the original coarse edge followed by the terminal tree path.

Consequently each `U_e(U_e^0)^{-1}` is a product of at most eighteen such
conjugated plaquettes. Path lengths, the number of links in these paths,
and incidence at a fine edge are bounded integers of the fixed cell.
These statements hold on a covering lift of each word and then descend;
short periodic boxes cause repeated occurrences, which are counted with
their multiplicity. The adjoint antiperiodic sign is unchanged because
only the fundamental gauge words are being rearranged.

On every original supported field the existing cap gives

\[
 \|U_e(U_e^0)^{-1}-1\|\le18/120.
\]

All physical free coordinates therefore have a unique principal logarithm
`v_e=log(U_e(U_e^0)^{-1})` in one fixed strict ball. Choose a slightly larger
fixed ball still strictly inside the principal-log domain. Every derivative
of the logarithm and exponential used below is bounded on this ball. This
is a coordinate domain containing the entire admitted fiber; it is not a
claim that the admitted subset is convex or that its collar is positive
on artificial mixed fields.

## 2. Relative filling between two actual fields on one hard fiber

Let `U` and `V` have the same coarse products and based forest, with their
free logarithms in the fixed ball. Suppose the plaquettes of `V` obey
`max_p ||V_p-1|| <= theta`. For one conjugated plaquette the exact difference
is

\[
\begin{aligned}
 &A(U)U_pA(U)^{-1}-A(V)V_pA(V)^{-1}\\
 ={}&A(U)(U_p-V_p)A(U)^{-1}\\
 &+[A(U)-A(V)](V_p-1)A(U)^{-1}\\
 &+A(V)(V_p-1)[A(U)^{-1}-A(V)^{-1}].
\end{aligned}                                                    \tag{1}
\]

The identity terms in the second line of the naive difference cancel
exactly. Unitarity bounds the first displayed term by `||U_p-V_p||` and
the last two together by `2 theta ||A(U)-A(V)||`. For an inverse-oriented
face use

\[
 U_p^{-1}-V_p^{-1}=-U_p^{-1}(U_p-V_p)V_p^{-1};
\]

the same estimate follows. For any path, its difference is exactly the
sum over the position of its changed edge, with earlier factors evaluated
at `U` and later factors at `V`. Its norm is bounded by the sum of the
edge differences along the path. Products of the at-most-eighteen
plaquette factors are differenced by the same ordered telescoping.
Every occurrence is still confined to the fixed filling neighborhood.

The principal logarithm is uniformly Lipschitz on this fixed smaller
matrix neighborhood. In the existing notation `u_e=v_e-v_e^*`, where
`v^*` is the free logarithm of `V`, (1) therefore gives finite lists
`A_e,A'_e` in that neighborhood and one uniform constant `C_f` such that

\[
 |u_e|^2\le C_f\sum_{p\in A_e}2\|U_pV_p^{-1}-1\|^2
           +C_f\theta^2\sum_{f\in A'_e}|u_f|^2 .                \tag{2}
\]

To obtain (2), apply `(x+y)^2<=2x^2+2y^2` to the two sums in (1) and
`(sum_{i=1}^n a_i)^2<=n sum_i a_i^2` with their fixed occurrence counts.
Increase `C_f` by their fixed maximum and by the squared Lipschitz bound.
This specifies its dependence entirely by the finite word system. Each
face and each free link occurs in at most a fixed number of the lists.

Equation (2) is valid for every tuple in the fixed coordinate ball, whether
or not `U` is supported by the original collar. `V` only needs the stated
plaquette bound. Physical integration continues to carry the original
collar and Haar support. No inverse of an overlap matrix on an unsupported
tuple has been used.

## 3. A uniform reference Hessian without a flat coarse comparison

First put `V=U^0`, and differentiate the exact word comparison along
`v=t u` at `t=0`. Equation (2), divided by `t^2` and summed over edges,
gives

\[
 \sum_e|u_e|^2
 \le C\sum_p|\delta U_p|^2+C\theta^2\sum_e|u_e|^2.
\]

Choose the coarse cap so that the last coefficient is at most `1/2`.
Then the full covariant plaquette differential has a uniform lower
singular bound on every free coordinate. This calculation retains the
actual coarse parallel transports; their norms are one even for arbitrary
holonomies or nontrivial bundles.

For `S_B(v)=2 sum_p(2-Tr U_p(v,B))`, its second variation consists of the
positive square of that plaquette differential and a term linear in
`U_p^0-1`. The latter has absolute row and column bounds `C theta`, because
each face is a fixed word and the incidence is bounded. It follows, upon
reducing the cap once more, that

\[
 0<b_-1\le D_v^2S_B(0)\le b_+1,
\]

with positive fixed `b_-,b_+`. The matrix has a fixed finite range. Its
third and every fixed higher derivative have bounded local tensor norms.
The force has `||D_v S_B(0)||_infty<=C theta`, by the same face expansion.
All these bounds concern the actual Wilson action with the original factor
two. The smooth collar, full lifted Pfaffian and their exact scalar factors
remain additional factors of the physical law.

For completeness a finite-range matrix in this spectral window has a
uniform exponentially summable inverse. Choose `M>b_+` and expand

\[
 (D_v^2S_B(0))^{-1}
 =M^{-1}\sum_{n\ge0}(1-D_v^2S_B(0)/M)^n.
\]

The `n`th term vanishes beyond `n` interaction ranges and has operator norm
at most `(1-b_-/M)^n`. Counting the polynomially many sites in a torus ball
and choosing a smaller positive exponential weight bounds its full row
and column sums independently of volume. In particular it is bounded on
the sup norm. No extensive operator-norm to sup-norm conversion is made.

## 4. The actual stationary center and its full relative energy

Use the inverse just constructed in the fixed-point equation obtained
by expanding `D_v S_B(v)=0` about zero. The nonlinear remainder has sup-norm
bound `C||v||_infty^2` and Lipschitz bound
`C(||v||_infty+||w||_infty)||v-w||_infty`, by finite incidence of the third
derivatives. On the ball of radius twice the inverse sup-norm bound times
`C theta`, the fixed-point map maps the ball into itself and is a strict
contraction for sufficiently small fixed `theta`. It gives the actual
stationary `v^*(B)`, with `||v^*||_infty<=C theta`. All its reference
plaquettes obey `||U_p(v^*,B)-1||<=C theta`.

The stationary Hessian remains in one uniform positive spectral window.
Its fixed real coarse-link derivatives follow by differentiating this
stationarity equation, using the same exponentially summable inverse and
finite local higher vertices. At each fixed order the resulting finite
tree convolutions are rooted and summable. This is the precise geometric
input used by the real-coarse-jet proof.

For the energy identity write `Q_p=U_p(v^*+u)U_p(v^*)^{-1}`. Direct expansion
of the fundamental trace gives exactly

\[
\begin{aligned}
 E(U_p(v^*+u))-E(U_p(v^*))
 ={}&E(Q_p)\\
 &-2\operatorname{Tr}[(Q_p-1)(U_p(v^*)-1)],
 \qquad E(P)=2(2-\operatorname{Tr}P).
\end{aligned}                                                     \tag{3}
\]

The second term has a linear Taylor part and a remainder `H_p` with zero
value and first derivative at `u=0`. Its second derivatives are bounded
by `C theta` on the entire fixed coordinate ball, since the second factor
in its trace is at most `C theta` and all derivatives of the first factor
are bounded fixed-word derivatives. The integral Taylor formula gives

\[
 |H_p(u)|\le C\theta\sum_{e\in\operatorname{supp}p}|u_e|^2.
\]

Summing the linear parts gives zero by the actual stationarity equation.
Thus `S_B(v^*+u)-S_B(v^*)=sum_p[E(Q_p)+H_p(u)]` exactly. Applying (2) with
`V=U(v^*)`, and reducing the uniform cap, absorbs both its `theta^2` term
and the signed `H_p` contribution. The centered action has a uniform
positive quadratic reserve on the entire coordinate ball. The local
positive atoms `R_e,R_p` of the real-gas proof now follow directly from
(2) with their original definitions and fixed small coefficient `alpha`.

The stationary center lies in a uniform strictly positive region of the
original collar after a final cap reduction. Compact-log extensions used
for gas estimates can be clipped into the larger fixed ball. The word
inequality and its positive atoms remain valid there; original collar
factors still set every forbidden physical tuple to zero.

## 5. Scope and use

The domain is the set of coarse fields with a sufficiently small fixed
plaquette cap, retaining arbitrary coarse holonomies and every topological
class represented in that domain. It is not a small sup-link neighborhood
of a single flat toron. Every fine field in the original supported hard
fiber over such a coarse field is included, as are all its source sectors.

This lemma supplies intrinsic geometry, local scalar reserve, the stationary
center and its finite real jets for the source-complete compact gas. It
does not prove that the exact next coarse marginal stays in this domain,
nor does it delete the image outside it. Stochastic coarse-domain retention,
physical massless source bounds and iteration remain separate obligations.

No milestone is awarded by this author note. The proof, exact word checks,
and the three gas suppliers require distinct analytic review before C11,
C12 or C13 can be assessed.
