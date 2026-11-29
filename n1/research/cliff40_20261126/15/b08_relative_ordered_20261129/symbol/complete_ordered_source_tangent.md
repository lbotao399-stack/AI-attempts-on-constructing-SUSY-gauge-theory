# Exact local tangent of the complete ordered electric remainder

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ordered_symbol`.
Task `cliff40-15`, Issue 149, PR 166. Immutable scientific input:
`6e6b8a885167a7d4005d531344b4b8f713c34380`.

The entire outgoing and incoming electric remainder admits the exact
ordered decomposition below. It expresses the two-sided epsilon term
as a commutator with the full adjoint Haar Casimir and the four score
orders as local centered kinetic tangents plus complete double
commutators. It proves no current-relative estimate and introduces no
additional absolute bound or scoring claim.

Keep the original operators, source dictionary and domain:

\[
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2},\qquad
|m|\le\frac1{2592},\qquad \beta\ge4,\qquad
t=N/3,\quad 3\mid N,\quad N\ge36.
\tag{1}
\]

The original outgoing and incoming bonds are `e=(x,i)` and
`b=(x-e_i,i)`. The index b in a spinor position retains its distinct
original meaning. Every source below is the entire ordered canonical
source, with both original coherent orders, every occupation and every
gauge representation retained. Identities initially hold on the common
smooth domain; no unbounded factor is asserted to be a bounded map of
the complete physical current.

## 1. The epsilon term is an exact adjoint-Casimir commutator

The inherited Haar brackets are

\[
[L_e^k,L_e^\ell]=-\epsilon_{k\ell j}L_e^j,
\qquad
[R_b^k,R_b^\ell]=+\epsilon_{k\ell j}R_b^j.
\tag{2}
\]

The adjoint Haar Casimir in this calculation means the operation
which sends an insertion to the sum of its three double commutators
with the same bond's Haar generators. The operation acts on the
complete insertion. Its composition with the electric anticommutator
has the following exact outgoing identity:

\[
\begin{aligned}
&\sum_k[L_e^k,[L_e^k,
 \{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}]]
\\
&\quad-\left\{L_e^j,
 \sum_k[L_e^k,[L_e^k,
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]]\right\}
\\
&=4\sum_{k,\ell}\epsilon_{k\ell j}
 L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^\ell.
\end{aligned}
\tag{3}
\]

For a fixed j in (3), the original source has that fixed color. The
complete color sum is performed in (9) below. On the incoming bond
the Lie sign reverses the result:

\[
\begin{aligned}
&\sum_k[R_b^k,[R_b^k,
 \{R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}]]
\\
&\quad-\left\{R_b^j,
 \sum_k[R_b^k,[R_b^k,
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]]\right\}
\\
&=-4\sum_{k,\ell}\epsilon_{k\ell j}
 R_b^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]R_b^\ell.
\end{aligned}
\tag{4}
\]

For completeness, the first double commutator in (3), after applying
the derivation rule twice and subtracting its second line, is

\[
\begin{aligned}
&-2\{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
\\
&\quad+2\sum_{k,\ell}\epsilon_{k\ell j}
\{L_e^\ell,[L_e^k,
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\}.
\end{aligned}
\tag{5}
\]

The exact two-sided Haar identity [1, equation (9)] makes (5) equal
to the right side of (3). For (4), the first term remains minus twice
the original anticommutator; the epsilon coefficient changes from
plus two to minus two. The incoming two-sided identity is minus the
anticommutator plus twice the two-sided epsilon word. It therefore
gives exactly the minus four in (4). No complete source derivative
has been dropped.

## 2. Every score order and the local centered kinetic tangent

In this section `partial_beta^(e)` varies the original kinetic factor
of bond e only. It fixes the complete spatial potential v, the
canonical density and its entire source map, and every other kinetic
factor. The original one-bond scalar is
`lambda_0(beta)=2 exp(-beta) I_1(beta)/beta`.

Because the kinetic factors commute with their parameter derivatives,

\[
\begin{aligned}
&\left(\partial_\beta^{(e)}-\partial_\beta\log\lambda_0\right)
 [K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
\\
&=\frac12\left\{
\partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I,
K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}
\right\}.
\end{aligned}
\tag{6}
\]

The centered score commutes with the Haar generator on the same bond.
It is not moved through the source. Expanding two anticommutators
and one double commutator proves

\[
\begin{aligned}
&[\partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I]
 [K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^j
\\
&\quad+L_e^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
 [\partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I]
\\
&=\left(\partial_\beta^{(e)}-\partial_\beta\log\lambda_0\right)
 \{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
\\
&\quad-\frac12\left[
 \partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I,
 [L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
 \right].
\end{aligned}
\tag{7}
\]

The same expansion, with the complete incoming source untouched,
gives the other two original score orders:

\[
\begin{aligned}
&[\partial_\beta^{(b)}\log K-(\partial_\beta\log\lambda_0)I]
 [K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]R_b^j
\\
&\quad+R_b^j[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
 [\partial_\beta^{(b)}\log K-(\partial_\beta\log\lambda_0)I]
\\
&=\left(\partial_\beta^{(b)}-\partial_\beta\log\lambda_0\right)
 \{R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
\\
&\quad-\frac12\left[
 \partial_\beta^{(b)}\log K-(\partial_\beta\log\lambda_0)I,
 [R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]
 \right].
\end{aligned}
\tag{8}
\]

The scalar in (6)--(8) multiplies the differentiated insertion; these
formulas do not differentiate it a second time. The last lines of
(7)--(8) are full source double commutators. Dropping them would
amount to an additional false commutation of the score through the
complete density.

## 3. The entire ordered remainder

Apply (3)--(4) and (7)--(8) to [1, equation (10)]. The entire electric
remainder, after the inherited exact scalar absorption, is

\[
\begin{aligned}
T^{1/2}\Biggl\{
&\frac1{2\beta^2}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Biggl[
\sum_k[L_e^k,[L_e^k,
 \{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}]]
\\
&\quad-\left\{L_e^j,\sum_k[L_e^k,[L_e^k,
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]]\right\}
\\
&\quad+\sum_k[R_b^k,[R_b^k,
 \{R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}]]
\\
&\quad-\left\{R_b^j,\sum_k[R_b^k,[R_b^k,
 K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]]\right\}
\Biggr]
\\
&-\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Biggl[
\left(\partial_\beta^{(e)}-\partial_\beta\log\lambda_0\right)
 \{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
\\
&\hspace{21mm}+
\left(\partial_\beta^{(b)}-\partial_\beta\log\lambda_0\right)
 \{R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}
\Biggr]
\\
&+\frac1{2\beta}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Biggl[
\left[\partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I,
 [L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\right]
\\
&\hspace{19mm}+
\left[\partial_\beta^{(b)}\log K-(\partial_\beta\log\lambda_0)I,
 [R_b^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\right]
\Biggr]
\Biggr\}T^{1/2}.
\end{aligned}
\tag{9}
\]

The incoming epsilon sign in the native remainder and the minus four
in (4) multiply to the plus incoming adjoint-Casimir commutator in
(9). Both outer transfer half-powers are unchanged. The entire
spatial and Clifford contraction occurs before any physical trace.

The previous scalar absorption remains exactly the one in [1]: the
anticommutator part of the symmetric epsilon identity is
`T_(chi_a^E)/beta`; it cancels the same term on the left of [2,
equation (10)]. The leading scalar remains `I_2(beta)/I_1(beta)`.
Equations (3)--(9) neither undo that cancellation nor introduce an
additional `1/beta` shift of the leading coefficient.

## 4. Scope at the original cut

Each local derivative in (9) acts on the interior source for its own
electric bond. The physical common beta derivative additionally
differentiates every other kinetic factor in that source, the spatial
potential v, the explicit `1/beta`, both boundary transfer
half-powers, and the two original thermal arcs. Those terms cannot be
identified with the native remainder in (9). The companion full
thermal response calculation retains them explicitly.

In particular, the second term of each adjoint-Casimir commutator
in (9) applies the three double Haar derivatives to the complete
primitive source before the electric anticommutator. Gauge invariance
of the full transfer does not set any one bond's such derivative to
zero. The score double commutators likewise retain that primitive
source. Thus (9) supplies an exact deformation identity, not a bounded
operation on the original complete electric-plus-magnetic column

\[
\left(
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right)_a,
\qquad
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2=N^3Z_Nc_2(t).
\tag{10}
\]

No mixed electric/magnetic term, signed source or source contact is
discarded. The required relative estimate for (9) against (10) is
open. No numerator sign, nonzero determinant along an admissible tuned
family, mass residual, full interacting integral, or additional
scientific credit follows from this calculation. The ledger and
assessments remain unchanged.

## Sources and exact verification

1. `b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md`,
   equations (9)--(11), immutable input above: complete two-sided Haar
   identity, scalar absorption, native remainder and physical norm.
2. `b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (7)--(10), same immutable input: original Haar signs,
   full density placement and unabsorbed electric identity.

`verify_complete_ordered_source_tangent.py` performs exact rewriting
in the universal enveloping algebra. It proves (3)--(4) for all three
colors and both Lie signs without imposing any commutation on the
complete source. It then checks (6)--(8), the composition giving
(9), and the inherited scalar cancellation. These are exact operator
algebra checks, not an estimate for the physical current norm.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ordered_symbol`.
