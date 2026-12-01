# Complete local-gauge comparison for the actual grouped history

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT GPT-6 Astra Pro, delegated agent `bottleneck_audit`.
Issue #92; Wilson--Majorana route. Canonical input:
`8316bf4e302d1e3c734f433907e174c983628666`.
This calculation supplies the local comparison and quotient arguments for
[the intrinsic linear-covariance theorem](intrinsic_linear_covariance.md).
It requires a separate AI mathematical review.

## 1. Unchanged fields, kernel, and domain

Keep the exact notation and matrices of
[`stage45_20261124/curved_grouped_fermion_mean.md`](../stage45_20261124/curved_grouped_fermion_mean.md),
equations (1)--(4). Thus the starting repeated-free depth is `b=3^j`,
the group size is `L=3^k`, `k>=1`, and

\[
Q_{\rm history}=Q_3(U_{k-1})\cdots Q_3(U_0),\qquad
\kappa_L=\frac2{L-1},\qquad
\mathcal A=D_b^{\rm cov}(U_0)+\kappa_LQ_{\rm history}^{\dagger}Q_{\rm history}.
\tag{1}
\]

All twelve site spinor/color coordinates, every history field and every
path are retained. The curvature stabilizer and its exact opposing
interaction cancel before (1), as in that source; no physical interaction
is deleted. On the integer cover assume the original fundamental bounds

\[
\|I-U_{0,p}\|\le\varepsilon,
\qquad
\left\|U_{t+1}(x,\mu)
-U_t(3x,\mu)U_t(3x+\widehat\mu,\mu)
 U_t(3x+2\widehat\mu,\mu)\right\|\le\varepsilon.
\tag{2}
\]

The second bound holds for every actual intermediate edge and
`0<=t<k`. The paths and root frames are exactly those of the normalized
physical kernels. These assumptions place a domain restriction on a
conditional estimate; they do not remove the complementary histories
from the original integration.

The full free kernel obeys

\[
\|D_b(x-y)\|\le4e^{-\sigma|x-y|_1},\qquad
\sigma=(2^{21}\pi^2)^{-1}.
\tag{3}
\]

The covariant completion averages all twenty-four coordinate-order
shortest paths, with all actual multiplicities, as defined in
[`curved_fermion_reference.md`](../stage35_followup_20261124/gauge/curved_fermion_reference.md).
The functions `S_0,S_1,S_2` below are its exact lattice sums, equation (4).
In particular

\[
S_1(e^{-\sigma})=\sum_{z\in\mathbb Z^4}|z|_1e^{-\sigma|z|_1},\qquad
S_2(e^{-\sigma})=\sum_{z\in\mathbb Z^4}|z|_1^2e^{-\sigma|z|_1}.
\tag{4}
\]

## 2. A global tree gauge for one localized vector

Fix the integer anchor of one localization window. In this section,
distances are measured from that anchor, and the complete vector `v` has
support within its `l1` ball of radius `r`, with `r>=L`.

For each site take the path from the anchor in increasing coordinate
order, with the actual signs of its four displacements. Gauge-transform
by its full fundamental transport. This gauge is defined on the entire
integer cover; it is used only for this norm estimate. It is not required
to be periodic, and is not a change in the regulator or the gauge measure.

Appending a positive or negative edge in direction `mu` to a coordinate
path and moving that edge into coordinate order requires at most

\[
\sum_{\nu>\mu}|z_\nu|\le |z|_1
\tag{5}
\]

elementary plaquette interchanges. Cancellation of opposite consecutive
edges removes no plaquette and increases no count. At each interchange
the exact path word changes by a unitarily conjugated elementary
plaquette, or its inverse. Telescoping the complete words and using (2)
therefore bounds the transformed fundamental edge by

\[
\|U^{\rm tree}(z,z\pm\widehat\mu)-I\|
\le |z|_1\varepsilon.
\tag{6}
\]

For a path of `ell` unit edges starting at a support site `y`, the vertex
before its `s`th edge lies at distance at most `r+s`. Consequently

\[
\begin{split}
\|U^{\rm tree}_{\rm path}-I\|
&\le\varepsilon\sum_{s=0}^{\ell-1}(r+s)\\
&=\varepsilon\left[\ell r+\frac{\ell(\ell-1)}2\right]
\le\varepsilon\ell(r+\ell).
\end{split}
\tag{7}
\]

For fundamental unitary matrices `U,V`, conjugating a traceless matrix
and adding and subtracting `V X U^dagger` gives the full adjoint bound

\[
\|\operatorname{Ad}U-\operatorname{Ad}V\|
\le2\|U-V\|.
\tag{8}
\]

Equations (7)--(8) hold even when the path leaves the localization box.
Their right side is allowed to exceed the compact trivial bound. This
observation retains the entire exponentially decaying Dirac kernel;
no long-path truncation, output restriction, or discarded tail occurs.

## 3. The complete Dirac comparison, including all long paths

Conjugate the fine vector and all level-root frames by the tree gauge,
using the value of the fine gauge at each root. Let the superscript
`tree` indicate this unitary conjugation in the following estimate.
For a column `y` in the support of `v`, every actual path in the
twenty-four-path kernel has length `ell=|x-y|_1`. Reverse its orientation
when necessary to start at `y`; inversion preserves its distance from
the identity and permutes the same complete path family. Equations (3), (7)
and (8) give

\[
\left\|
\bigl(D_b^{\rm cov,tree}-D_b^{\rm free}\bigr)(x,y)
\right\|
\le8\varepsilon e^{-\sigma\ell}\ell(r+\ell).
\tag{9}
\]

The average of the twenty-four bounds is the same bound. Summing (9)
over every output `x` gives the column sum

\[
8\varepsilon\bigl[rS_1(e^{-\sigma})+S_2(e^{-\sigma})\bigr].
\tag{10}
\]

For a fixed output row, restrict the column sum to the support of `v`,
then enlarge that positive sum to all lattice displacements. It has
exactly the same bound (10). The block Schur inequality, on the full
spinor/color matrices, thus proves

\[
\left\|
\bigl(D_b^{\rm cov,tree}-D_b^{\rm free}\bigr)v
\right\|_2
\le8\varepsilon\bigl[rS_1(e^{-\sigma})+S_2(e^{-\sigma})\bigr]
\|v\|_2.
\tag{11}
\]

This compares the complete operators on a localized vector. It is not a
lower singular-value claim about a principal compression of either
operator.

## 4. Actual interlevel transports and the full Gram term

Expand an actual level-`t` edge into its straight first-level word of
length `3^t`. If the fundamental error of this substitution is `e_t`,
then the exact unitary-product telescoping identity gives

\[
e_0=0,\qquad e_{t+1}\le\varepsilon+3e_t,
\qquad e_t\le\frac{3^t-1}{2}\varepsilon.
\tag{12}
\]

One complete entry of `Q_history` contains at most eight actual forest
edges at each of the `k` levels. Its unfolded fine path has length at
most

\[
8\sum_{t=0}^{k-1}3^t=4(L-1),
\tag{13}
\]

and its fundamental unfolding error is at most

\[
8\sum_{t=0}^{k-1}e_t
\le4\varepsilon\left[\frac{L-1}{2}-k\right]
=2\varepsilon(L-1-2k)
\le2(L-1)\varepsilon.
\tag{14}
\]

An entry of `Q_history^dagger Q_history` joins two fine sites in one
complete `L^4` cell. It is their full pair transport, with exact scalar
weight `L^{-4}`. Its unfolded fine path has length at most `8(L-1)`,
and its fundamental unfolding error is at most `4(L-1)epsilon`.
Reverse the full pair transport when necessary, preserving its norm.
Starting at its support column and applying (7)--(8) gives the adjoint
pair discrepancy bound

\[
\begin{split}
2\varepsilon\left[
8(L-1)\bigl(r+8(L-1)\bigr)+4(L-1)\right]
={}&\varepsilon\left[
16(L-1)r+128(L-1)^2+8(L-1)\right].
\end{split}
\tag{15}
\]

There are exactly `L^4` entries of weight `L^{-4}` in every complete
cell row and column. Restricting columns to the support of `v` does not
increase either sum. Multiplication by the unchanged lift
`kappa_L=2/(L-1)` and the same block Schur inequality therefore give

\[
\begin{split}
&\left\|\kappa_L
\left[
(Q_{\rm history}^{\rm tree})^{\dagger}Q_{\rm history}^{\rm tree}
-Q_L^{\dagger}Q_L\right]v\right\|_2\\
&\qquad\le\varepsilon\left[32r+256(L-1)+16\right]\|v\|_2
\le288r\varepsilon\|v\|_2.
\end{split}
\tag{16}
\]

The last inequality uses `r>=L`: `256(L-1)+16<=256r`.
No coisometry is replaced in (1). Equation (16) estimates the difference
between the actual composed coisometry and the flat one after retaining
all substitutions and their errors.

## 5. Local singular comparison with a linear curvature cost

Combining (11) and (16), and using `r>=1`, proves the complete estimate

\[
\boxed{\quad
\left\|(\mathcal A^{\rm tree}-\mathcal A_{\rm free})v\right\|_2
\le r\varepsilon
\left[8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288\right]\|v\|_2.
\quad}
\tag{17}
\]

The bracket is a fixed explicit number independent of the starting depth,
group size, volume, anchor and background holonomies. For the companion
window of fine-coordinate half-width `K L`, use `r=4K L`. The resulting
loss is `4K L epsilon` times the displayed bracket.
Together with the full flat inverse bound `327L`, a condition proportional
to `L^{-2}` therefore suffices. The companion proof specifies the exact
constant and the independent localization commutator budget.

The same reasoning applies to the full adjoint operator, by reversing
every path and using the identical absolute kernel bound. Addition of a
real scalar reference mass changes the singular lower bound by at most
its absolute value. Neither statement assumes a physical spectral gap.

## 6. Exact passage of the singular estimate to every finite torus

All preceding estimates are on the periodic integer cover. They permit
nonperiodic local tree gauges and arbitrary compact holonomies. After
the localization proof supplies

\[
\|\mathcal A v\|_2\ge c\|v\|_2
\tag{18}
\]

for every finitely supported complete cover field, apply the existing
[`cover_quotient_gap.md`](../stage35_followup_20261124/gauge/cover_quotient_gap.md)
to the positive operator `A^dagger A`, rather than to the nonsymmetric
Dirac operator itself. Here `c` is exactly the positive singular constant
of the companion theorem.

For clarity, all moment hypotheses of that argument hold. Equation (3)
and the exact cell Gram row/column sum one give

\[
\begin{aligned}
\sup_x\sum_y\|\mathcal A(x,y)\|
&\le4S_0(e^{-\sigma})+\kappa_L,\\
\sup_x\sum_y|x-y|_1\|\mathcal A(x,y)\|
&\le4S_1(e^{-\sigma})+8.
\end{aligned}
\tag{19}
\]

The same bounds hold for column sums. The Gram displacement is at most
`4(L-1)` inside an `L^4` cell, so its contribution to the second line is
at most `kappa_L 4(L-1)=8`. Convolution and
`|x-y|_1<=|x-z|_1+|z-y|_1` now give complete row and column bounds for
`A^dagger A`:

\[
\begin{aligned}
\sup_x\sum_y\| (\mathcal A^\dagger\mathcal A)(x,y)\|
&\le[4S_0(e^{-\sigma})+\kappa_L]^2,\\
\sup_x\sum_y|x-y|_1\|(\mathcal A^\dagger\mathcal A)(x,y)\|
&\le2[4S_0(e^{-\sigma})+\kappa_L][4S_1(e^{-\sigma})+8].
\end{aligned}
\tag{20}
\]

The quotient of the square is exactly the square of the quotient. To
check this without dropping a winding, retain the notation `Omega,N`
and the unit-modulus thermal character `epsilon(n)` from that source:

\[
\begin{split}
&(\mathcal A_{\Omega,\epsilon}^{\dagger}
  \mathcal A_{\Omega,\epsilon})(x,y)\\
&=\sum_{z\in\Omega}\sum_{p,q\in\mathbb Z^4}
 \mathcal A(z,x+pN)^\dagger\mathcal A(z,y+qN)
 \overline{\epsilon(p)}\epsilon(q)\\
&=\sum_{n\in\mathbb Z^4}\epsilon(n)
  \sum_{z'\in\mathbb Z^4}
  \mathcal A(z',x)^\dagger\mathcal A(z',y+nN)\\
&=(\mathcal A^\dagger\mathcal A)_{\Omega,\epsilon}(x,y).
\end{split}
\tag{21}
\]

The second equality uses periodicity, `z'=z-pN` and `n=q-p`; the
character is multiplicative. The finite absolute sums (19)--(20)
justify rearrangement. Applying the cited complete cover estimate to
(18) squared, and then using (21), proves

\[
\mathcal A_{\Omega,\epsilon}^{\dagger}
\mathcal A_{\Omega,\epsilon}\ge c^2I,
\qquad \|\mathcal A_{\Omega,\epsilon}^{-1}\|\le c^{-1}.
\tag{22}
\]

The finite matrix is square, so this lower singular bound proves
invertibility. There is no lower restriction on a compatible torus
period. All winding terms and the original thermal spin character
remain. This argument avoids imposing an artificial boundary condition
on a localization patch.

## 7. A larger domain with the actual interlevel scaling

The original common bound in (2) is not necessary. Retain its fine
plaquette bound with value `epsilon`, and let `epsilon_t` in this
section denote the bound on the actual level-`t` discrepancy in the
second part of (2). These bounds may differ. No field or kernel is changed by
recording these distinct geometric tolerances.

The unfolding recurrence is now the exact inequality

\[
e_{t+1}\le\varepsilon_t+3e_t,
\qquad
e_t\le\sum_{s=0}^{t-1}3^{t-1-s}\varepsilon_s.
\tag{23}
\]

For a Gram pair, the two paths each use at most eight edges per level.
There is then a factor two from the adjoint comparison and the unchanged
lift factor `2/(L-1)`. Interchanging the two finite positive sums gives
the exact full interlevel contribution

\[
\begin{split}
\frac{64}{L-1}\sum_{t=1}^{k-1}e_t
&\le\frac{64}{L-1}
 \sum_{s=0}^{k-2}\varepsilon_s
 \sum_{t=s+1}^{k-1}3^{t-1-s}\\
&=\frac{32}{L-1}
 \sum_{s=0}^{k-2}(3^{k-1-s}-1)\varepsilon_s.
\end{split}
\tag{24}
\]

The sum is empty for `k=1`; `Q_history` then depends only on `U_0`.
The last field `U_k` is retained in the physical history, but it does
not enter this conditional fermion matrix. Its discrepancy need not be
bounded to prove this fermion estimate.

Repeating (9)--(16) without the common-discrepancy estimate (14) proves

\[
\begin{split}
\| (\mathcal A^{\rm tree}-\mathcal A_{\rm free})v\|_2
\le\Bigg\{&r\varepsilon
 [8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288]\\
&+\frac{32}{L-1}
 \sum_{s=0}^{k-2}(3^{k-1-s}-1)\varepsilon_s\Bigg\}\|v\|_2.
\end{split}
\tag{25}
\]

The first line includes only the curvature comparison and conservatively
bounds `32r+256(L-1)` by `288r`. The second line is the entire
interlevel contribution, not a sampling of histories.

In particular, take one positive dimensionless tolerance `epsilon_*`, with
the actual bounds

\[
\sup_p\|I-U_{0,p}\|\le\frac{\varepsilon_*}{L^2},\qquad
\sup_{x,\mu}\|U_{s+1}(x,\mu)-U_s(3x,\mu)
 U_s(3x+\widehat\mu,\mu)U_s(3x+2\widehat\mu,\mu)\|
\le\frac{\varepsilon_*9^s}{L^2}.
\tag{26}
\]

All `0<=s<k` can be included; (25) uses only `0<=s<=k-2`.
The relevant geometric sum is exactly

\[
\begin{split}
\sum_{s=0}^{k-2}(3^{k-1-s}-1)9^s
&=3^{k-1}\frac{3^{k-1}-1}{2}
  -\frac{9^{k-1}-1}{8}\\
&=\frac{L^2}{18}-\frac L6-\frac{L^2}{72}+\frac18\\
&=\frac{(L-1)(L-3)}{24}.
\end{split}
\tag{27}
\]

Consequently (24) is at most

\[
\frac{4\varepsilon_*(L-3)}{3L^2}\le\frac{4\varepsilon_*}{3L}.
\tag{28}
\]

With the actual companion window radius `r=4K L`, (25) therefore has
the explicit local loss

\[
\frac{\varepsilon_*} L
\left\{4K[8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288]
                         +\frac43\right\}.
\tag{29}
\]

For example the fixed condition

\[
0<\varepsilon_*\le
\frac1{5232K[8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+289]}
\tag{30}
\]

makes (29) at most `1/(1308L)`, since `K>=1` and
`4/3<=4K`. The independent commutator budget is unchanged, so the
companion theorem gives the same full inverse bound `654L`.

If the starting spacing is `a` and the retained physical spacing is
the original `R=aL`, the right sides of (26) are exactly

\[
\varepsilon_*\frac{a^2}{R^2},\qquad
\varepsilon_*\frac{(3^s a)^2}{R^2}.
\tag{31}
\]

Thus this conditional domain permits interlevel discrepancies at the
squared spacing of their own level. It does not require every coarse
discrepancy to shrink at the finest squared spacing. No assertion about
the probability of (26), or the normalized interacting density on its
complement, follows from this geometric estimate.

## 8. Scope

The new part is the complete local comparison (17), with its linear
patch-radius dependence, followed by the singular-value quotient
identity (21). The actual twenty-four-path Dirac kernel and the actual
multilevel forest are both retained; long paths are summed in (10).
The companion theorem supplies the partition, commutator, full inverse
and original-source consequences.

These are conditional reference estimates on (2). They do not prove the
weight of that domain, mixed rough-history integration, the generated
nonlinear interaction bound, signed physical normalization or the
interacting critical mass. No milestone status or score changes here.
