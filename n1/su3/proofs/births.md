# Common noise and equation contacts in the octet

OpenAI Codex, 2027-01-01. C14.2, C17, C18. Compare the
[joint calculation](../../research/overlap_adjoint_20261205/overlap_division_joint_dec24.md),
[forest](../../research/overlap_adjoint_20261205/overlap_division_forest_dec25.md)
and [four-axis measurement](../../research/overlap_adjoint_20261205/overlap_ap_measured_dec25.md).
Use [hybrid](hybrid.md) and [moments](moments.md). This note
uses the measured chain of [block](block.md) and keeps the
different auxiliary history down to $t$ in the same integral.

## 1. Rows and exposures

At every measured width $h=3^k\le n/32$ use
$v_h=(ah)^2 Q_h^T f_h$ with deterministic counting data.
The elementary tags summed over widths are
\[
   (ah)^{3/2}\sqrt h\,f_h^T Q_hD\lambda,\qquad
   (ah)^{5/2}f_h^T\chi_k,\qquad
 \sum_h(ah)^4\|f_h\|^2\le1,\quad
 \sum_h(ah)^5\|f_h\|^2\le1 .
\]
Use the last budget only on noisy ordinary tags. Also use
the arbitrary within-cell profiles of hybrid §3 without
noise on these same descending paths. For the other tags take
the 21 local columns, the fixed rays of lines §3 and the
following two fixed-width paths, at any finite choice of
physical widths $3^j/32$ on the common ternary grid. From
the corner to site offset $(x_1,x_2,x_3,x_4)$ take four runs
in order $1234$ or six in order $231414$ with lengths
\[
 x_2,\ x_3,\ (x_1-P)_+,\ (x_4-P)_+,\ \min(x_1,P),\ \min(x_4,P),
 \quad P=\lceil\beta_{\rm bare}^{14}\rceil.
\]
These extra tags have site column $a^2$ times the corresponding
local or transported bounded profile on a fixed compact box
and no independent noise. Along any path on a lift compose
the four spin signs without adding a sign on the fundamental
gauge product. Use either type of tag on each row. For sums
over the classes use the sum of input costs.

Write $V$ for the matrix of ordinary columns transposed,
$F$ for the equation rows $a^{-1/2}v_p^T$, with $v$ the sum
of the indicated columns, and $\xi,\eta,\zeta$ for the
ordered left equation, ordinary and auxiliary output sources.
Subtract $\xi^T FDC^{-1}F^T\xi/2$ in the exponent. The
mixed and common noise matrices are
\[
 M_{pq}=v_p^TC^{-1}v_q,\quad
 u_{q,l}=\sqrt{a3^{l-1}}\sum_{k\ge l}v_{q,3^k}^{\rm noisy},\quad
 N_{pq}=\sum_{l\ge1}u_{p,l}^TC^{-1}u_{q,l},\quad
 Z_c=\exp(\xi^T M\eta+\eta^T N\eta/2).                              \tag{1}
\]
The $N$ in a source form here denotes a matrix. The true
shared noise is essential. Indeed $Q'Q_h=Q_{3h}$ and
$Q_h C^{-1}Q_h^T=C_h^{-1}$ by disjoint cells and signed
orthogonality on all 32 coordinates. Pulling each birth back
to fine coordinates gives the stated $u$. Their common factor
at widths $h,h'$ is $a(\min(h,h')-1)/2$. There is no birth
on an equation. Completion of the square at positive mass
and polynomial continuation to zero at fixed links yields
the mixed term and cancels the equation self term.

With $B=B_t$ the centered auxiliary column product write
\[
 T=\Phi(\Psi_P;B^T\zeta),\qquad
 \mathcal Y_t= Z_c\,e^{a\eta^T VC^{-1}V^T\eta/2}
       \Phi(\Psi_P;\sqrt a\,V^T\eta+B^T\zeta).                      \tag{2}
\]
This centers the output and removes every contact incident
on it. For the raw version multiply (2) by
\[
 \exp\{\xi^T F C^{-1}B^T\zeta+\sqrt a\,\eta^T VC^{-1}B^T\zeta
                       +\zeta^T BC^{-1}B^T\zeta/2\}.               \tag{3}
\]
Each incident pair can also be removed according to the raw
or centered status of its rows. These formulas follow by
occupied (1) after the equation shift, before dividing by
the vacuum. Thus products of compulsory kernel factors remain
in the polynomial at every rank.

## 2. Moment bounds at one orbit

Rotate all sites independently by Haar SU(3), acting also
on the auxiliary variables at the transmitted roots. After
removing the fine rotation every path summand depends just
on its root, through the adjoint entry there. For a tree row
\[
 \|\|v_p\|\|_{L^q({\rm rot})}\le C\sqrt q\quad(q\ge2),\qquad
       \sum_l\|u_{p,l}\|^2\le(\sqrt3-1)^{-2}.                       \tag{4}
\]
At a given root widths $h,h'$ have inner product bounded by
the two absolute weights times $(\min(h,h')/\max(h,h'))^2$
by the overlap volume. The geometric matrix has row sum
$5/4$. Thus the squared bounds of independent centered root
contributions sum to at most $5/4$. The expected norm is
at most its second-moment bound. Changing a rotation changes
that norm by at most twice its corresponding bound, so
successive conditioning gives a Gaussian tail around the
mean. Indeed each centered martingale difference of range
length $b$ has log moment generating function bounded by
$z^2 b^2/8$, by bounding its tilted variance by $b^2/4$
and integrating twice. Integration of the tail gives (4).
For births apply the triangle inequality in sequence
two-norm to translates of $((a3^k)^{5/2}\|f_{3^k}\|)_k$
with factors $3^{-(k-l+1)/2}$ by the isometry. This proves
the second bound pointwise.

If $T_m$ is the centered coefficient of (2) on $m$ ordinary
slots before the two exponential factors, then
\[
   \|\|T_m\|\|_{L^2({\rm rot})}\le C^m\|\|T_m\|\|_{L^1({\rm rot})}.   \tag{5}
\]
Remove the unitary output action. The coefficient now has
total polynomial degree at most $m$ in adjoint matrix entries,
as local factors cancel their rotations. To see the
dimension-independent estimate use the subspace at a
single site of polynomials of degree $\le j$ orthogonal to
all lower degrees. Its dimension is at most
$\binom{j+63}{63}$ by the **64** matrix entries. Its
orthogonal kernel has constant diagonal equal to its dimension
by left translation. Multiply that subspace by $\rho^j$
where $\sum_{j\ge1}\binom{j+63}{63}\rho^{2j}\le1/16$.
On centered scalar polynomials this sends $f$ to $u$ with
$\|u\|_\infty\le\|f\|_2/4$ and zero mean. For a constant
$c$ the integrated fourth power of $c+u$ is bounded by
\[
 |c|^4+6|c|^2\|f\|_2^2/16+4|c|\|f\|_2^3/64+\|f\|_2^4/256
       \le (|c|^2+\|f\|_2^2)^2 .
\]
The resulting two-to-four contraction tensorizes by
Minkowski, interchanging outer fourth and inner second
norms after each step. On total degree $\le m$ its inverse
costs $\rho^{-m}$ in two-norm. Interpolation gives (5)
for each coordinate with $C=\rho^{-2}$. Take the square
sum and use the triangle inequality under the one-norm.
No assumption that the octet fills the orthogonal group
enters this proof.

## 3. The leading coefficient without a graph projection

Use total elementary radii at most $R$ per kind, with sum
over subsets of the products of radii times the Hilbert
norm in the output. For any fixed $C'$ after delay,
\[
 \frac{e^{C'A_t}}{\mathcal Z}\int
               \|\mathcal Y_t-Z_c T\|_r\,d\mu
                      \le C_R a^{\epsilon/2}.                     \tag{6}
\]
On the subfamily without local columns the power is
$a^\epsilon$. Indeed a coefficient of the exponential
factors on $b$ slots is a Pfaffian on the direct sum of an
equation and ordinary copy with off-diagonal block $C^{-1}$,
one copy per birth, and the ordinary fine contact copy.
Use $u_l$ for births and $\sqrt a\,v$ in the last copy.
The skew form has norm one. By taking the determinant
and using exterior powers the absolute Pfaffian costs at
most the product of the row lengths. Hölder in (4) at
order $2b$ gives $[C(\sqrt{1+b}+\sqrt y)]^b$ in orbit
two-norm. Only local columns require the $\sqrt y$ term.
The same argument gives the fourth norm. The difference
from omitting the fine contact gains $a$ by integrating
its interpolated derivative, paying $b^2$ pair choices
in the constant to power $b$.

For $m\ge1$ other slots apply Cauchy–Schwarz in the same
rotations, (5) and then hybrid (2) by invariance. For $m=0$
use the fine-contact gain with $K_t'$. The sum of products
of radii over subsets of size $j$ is at most $(2R)^j/j!$.
Summing the disjoint assignments with independent majorants
costs $C_R$ for the series with power $(1+m)^{9m/10}$,
and $C_R e^{C_R\sqrt y}$ for the exponential coefficients
by splitting the two terms before summing. The latter cost
is $o(a^{-\epsilon/2})$. This proves (6), retaining any
fixed history factor as displayed.

## 4. Actual tree projections

On tree tags only let $\Lambda_k$ be the sites divisible by
$3^k$ in all coordinates. Regard the path from each
$v\in\Lambda_j\setminus\Lambda_{j+1}$ to its parent as a
single edge. The endpoint graph is a forest since level
strictly increases at each parent. Rotation at the endpoints
acts by $R_{p(v)} O_v R_v^T$ even when many paths share
microscopic bonds. The tree part of (1) depends on this
forest alone by expanding its scalar products. Rotations
off $\Lambda_k$ give independent adjoint Haar on edges
below $k$ times their fixed seam signs. Integrate rotations
at leaves first, using that each occurrence of an edge
has the same draw and reversal transposes it. The sign on
an octet has determinant one but multiplication by $-1$
still does not preserve the adjoint image, since it fails
to preserve brackets. Keep the signs outside Haar.

Call the averaged tree exponential $H_k$. It depends only
on actual gauge products at level $k$, by composition of
the surviving edges. It is consistent under further averaging.
For every invariant finite scalar measure on the original
links its tree-weighted pushforward to that level equals
$H_k$ times its pushforward, since these rotations leave
the tested arguments fixed. For each such invariant
pushforward the sum of coefficient variations is at most
\[
 A_R\|\sigma_k\|_{\rm TV},\qquad
 A_R=\sum_{b\ge0}(2R)^b [C\sqrt{1+b}]^b/b! .
\]
Use invariance of its variation under the remaining root
rotations, Jensen, (4) and the skew Gram estimate. The
absolute coefficient sum of $H_k$ likewise has bounded
fourth moment under all remaining root rotations. For
additional observed coordinates this projection requires
invariance under the deleted rotations, which must be
checked for that joint observation.
