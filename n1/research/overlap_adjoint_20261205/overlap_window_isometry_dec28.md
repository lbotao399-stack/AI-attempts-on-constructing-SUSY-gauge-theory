# A local measured row with cell isometry and positive pole gain

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **a7e8af46723c0a1bdd1ba3c8e949cfea551c8836**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Tangent (1)–(6)](overlap_window_tangent_dec28.md)
  **50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Repair §§2–3](overlap_occupied_repair_dec24.md)
  **675aca93ccc4f06c717cfcd21657901feff34368**.
* [Integrand §§1–3](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Stationary §§1–3](overlap_occupied_stationary_dec24.md)
  **be6db9289afcec35ad04616a858153b785a437dd**.
* [Components §§1 and 5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Mixed §§1–3](overlap_occupied_mixed_dec24.md)
  **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**.
* [Covariance §4](overlap_deletion_covariance_dec28.md)
  **89b056b1ff0df60f4d5663dd315b5c505665f604**.
* [Paths §§2 and 5](overlap_deletion_paths_dec28.md)
  **3308648c375533967c902e642faf16c92fb9cc40**.
* [Tree §§3–4](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [Match §§1–2](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Thread §§1–4](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Variation §§2–3](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.

## 1. What is changed

In the notation of Tangent we construct a measured matrix
$T^0_j$ on the **same** gauge step, with the wave omitted.
The original row $S$ includes the choice of compatible fine
links of Integrand §1. On the joint chart its transport
includes the root frame. We leave $S$, its wave and the
entire rectangular substitution on kets unchanged.
The new matrix only multiplies measured coefficients
like the weights in Thread §2. It is never used in a
determinant, a repair or a wave condition.

Write $P_x$ for a single sampled transport as in Tangent,
with its assigned root and order understood. The new row
has the same four sampling boxes and the same endpoints.
It preserves chirality and the paired real structures.
Its new matrices $T_x$, before averaging, will satisfy
$$
 \begin{aligned}
     {\rm Av}_r T_x T_x^*&=1\quad\text{on every draw at fixed }u,\pi,\\
     \|T^0_j\|&\le L^{-1/2}\quad\text{on every draw},\\
     T_x(0)&=1,\qquad (T_x)_1\big|_{\text{coarse field }0}=Y_x ,
 \end{aligned}                                                       \tag{1}
$$
where the last line is on the flat cover. At stationarity
$T_x-P_x$ has zero Taylor coefficients through degree two in
the coarse potential up to the short model error specified
below. In particular we keep the three tree coefficients
of the original assignment. $Y$ is as in Tangent §4.
The end at level $j$ is an external color and Weyl index,
with an ordinary retained root.

## 2. Realization with the two prescribed stationary jets

Choose the finite loops of Tangent §4. Form an endomorphism
$A_x$ based at the **output** root. Replace each linear curl
in $F_x$ by the Lie logarithm of an elementary plaquette,
transport it along a coordinate path back to the fine root
and include the root frame. Apply the indicated adjoint color
map and spin matrix there. Use a smooth covariant continuation
of the logarithm, cut off near the edge of a small identity
neighborhood. This has derivative one at identity. Thus
$A_x$ vanishes at the flat point and has fine derivative
$F_x$ at fixed coarse zero. It is invariant under the fine
slice changes and conjugates at the coarse root. At fixed
ratio all moments of its kernel and all required derivatives
are bounded by $C_L$. Make these choices simultaneously
for the paired rows.

Let $A_x^{\rm st}$ denote stationary substitution with the
actual classical step. Its two jets in the coarse field
have exponentially summable position kernels with uniform
constants at fixed $L$. Indeed each loop has fixed finite
support at this $L$, and the first two stationary kernels
and frame compensations have those bounds by Covariance §4.
Alternatively return to any tree slice by Stationary §2
before taking these derivatives. Only the root orbit remains
and the endomorphism is covariant under that orbit. This
shows that the two jets of the **same** function work on
every stationary tag.

Construct a coarse-link expression $A_x^{\rm sub}$ with
these two jets and zero constant. The linear term kills
gradients by covariance at zero constant. Use its axial
expansion in oriented coarse curls along coordinate paths
from $y$, then use actual transported plaquette logs
on those paths. Subtract the result through order two.
The new quadratic tensor kills a gradient in either
entry. Indeed differentiating the covariance equation
once in the gauge and once in the field leaves only
first derivatives of the difference on the other terms,
which vanish. Use the same expansion on both entries,
then actual transported curls in their given order.
Color tensors at the root intertwine simultaneous rotations
by constant gauge covariance. The polynomial loss in path
length in both expansions is absorbed by decreasing the
exponential rate as in Stationary §3 and Match §1.
Thus the coarse expression has the required jets and
the same type of sums uniformly at fixed $L$.

Cut the **coarse subtraction** at total length $\delta_L b$
as in Match §1, $b=b(x_j)$. Use the common good rectangle
at the root, with its complete guards, for the entire
$r$ cell. Include the fixed paths for all fine reads,
bond discrepancies and the stencils of Repair §3.
The prescribed guards can use a fixed enlarged rectangle.
For $b$ sufficiently large all added fixed fine radii
fit. Wrap the cover to the real side, including the signed
lift on the fermion endpoint. The omitted jets cost
$$
                    C_L(e^{-c_L b}+e^{-c_L n_j})                   \tag{2}
$$
in absolute rooted sums with any required fixed number
of moments. Here $n_j$ is the side at level $j$.
This uses the common lift of Tree §4. A winding
difference has length at least a fixed multiple at
this ratio of $n_j$. Cut terms are themselves covariant.
Every term of the subtraction is zero at identity and
depends only on the coarse links. Thus no part of this
cut changes the fixed-coarse-zero fluctuation derivative.

On a successful test put
$$
 \begin{aligned}
      M_x&=(1+A_x-A_x^{\rm sub})P_x,\\
      H&={\rm Av}_r M_x M_x^*,\qquad T_x=H^{-1/2} M_x .             \tag{3}
 \end{aligned}
$$
Use a common $H$ at fixed $y,u,\pi$. Since the based
curvatures are small and the short sums uniformly
bounded, $H$ is within $1/2$ of identity after delay
on the good test. All plaquette bounds needed for the
fixed loops follow from the regular rectangles,
enlarging the tested stencil before choosing delay.
Use the positive square root. On a failed test take
**all** $T_x=P_x$ on that cell, including the original
clipped links. The masks are predicates of the actual
history. If a matrix needs evaluation in a term with
deleted tests, use a bounded smooth continuation
agreeing on the successful domain, for example a smooth
cutoff of the correction in a matrix neighborhood of
$H=1$ where the series converges. Keep the original
mask. This continuation is only for estimates on the
separated terms of Integrand §2.

Here are the cost and covariance properties needed later.

1. The factor (3) and the correction to the original path
   are endomorphisms at the root multiplying a covariant
   path. Under the common tree or joint frame change
   they have the same two-end law as the original $P_x$.
   Only $P_x$ carries the seam sign. Adjoint color and
   the paired spin reality are preserved by sums, products,
   adjoints and real functional calculus in (3).
2. The unweighted zeroth norm of $T_x$ is bounded by
   two after delay on all intact draws, since the
   perturbations tend uniformly to zero on the chart
   and $P_x$ is isometric elsewhere. All positive
   normalized derivatives through order six on a
   common weak chart cost $C_L(1+b)^C\tau(x_{j+1})$
   as for Thread §2. For the added terms use the
   exponential sums with path moments, a factor of the
   weak radius per direction, and the convergent
   inverse-square-root series. The unscaled derivatives
   through order eight needed for Taylor comparison
   are bounded by $C_L(1+b)^C$. The adjoint here means
   the real matrix function in real link coordinates.
   In a Taylor extension continue its real coefficients.
   No derivative of a discrete predicate occurs.
   The enlarged read is assigned the root and a
   bounded cover in the radius-$b$ metric. One may
   take $\delta_L$ small so that its extra radius is
   below $b$ before adding the fixed guards.
3. On the stationary branch $M_x-P_x$ through order
   two costs (2). Since ${\rm Av}_r P_xP_x^*=1$
   identically, the same holds for $T_x-P_x$. This uses
   the actual nonlinear stationary background. At fixed
   coarse zero $(M_x)_1=P_{x,1}+F_x$ and
   $(H^{-1/2})_1=-\operatorname{Herm}{\rm Av}_r(M_x)_1$
   so the derivative in (1) is exact.

Finally the first line of (1) is immediate from (3)
and the failure prescription. For fixed $u,\pi$ the
cells $Ly+u+r$ partition the fine torus as $y$ ranges
over the coarse torus. The matrix with row entries
$L^{3/2}L^{-4}T_x$ has product with its adjoint equal
to $L^{-1}$ times the identity by that partition.
The signs in the lift have modulus one. Use convexity
of the operator norm in $u,\pi$ to get the second line
of (1). The argument makes no independence assumption
on the $H$ matrices, the cells or the choices of tests.
On the intact step the row and column sums of the
matrix of entry norms are at most $2L^{3/2}$ and
$2L^{-5/2}$, respectively.

## 3. The one-ended change

At $B_{\rm coarse}=0$ use the cover unit covariance of
Tangent §1. With all regular tests at their flat values
put $\Delta=T^0_j-S$. Let $\delta_j$ be the real
normalized Weyl trace of the fractional pole of
$$
                  \langle[\Delta K S^T]_2\rangle ,                 \tag{4}
$$
where the subscript denotes the homogeneous quadratic
in joint fluctuations and we divide on the **right**
by the free outgoing $K_0$ on the soft mode. This
definition keeps the conjugate charge off the right
end throughout. Use either Weyl block separately.
Write $b_{T,j}=b_{X,j}+\delta_j$. Then
$$
 \boxed{\displaystyle
            b_{T,j}=\tfrac32 C_A I+O_J(1+\sqrt I).}                \tag{5}
$$
All constants in the error are fixed before the ratio,
including those in the choice of Tangent (5).

Indeed the first-order change is zero on average.
The reading of (4) is independent of joint completion
by the slice argument of Paths §2. The entire expression
with the endpoint frames is invariant under fine gauge
changes, and any mean first derivative from changing
local coordinates vanishes at zero by color. The same
holds for a contraction against the cubic, by integration
by parts in Mixed §1. A term with both end rows varied
has no pole at fixed $L$, by the single integrable
interior pole and the bounded covariance as in Paths §5.
There is no term with both variations on $K$ in (4)
because $\Delta(0)=0$. For a quadratic change in
the left row alone take its constant-input average.
For a change on that row and on $K$, the unvaried
right row selects the principal alias, all other
aliases having fourth-order zeros. Remove the exterior
pole first and then use Green's open response $G_x$
of Tangent §1. Every factor $L$ cancels as in Paths
§5, since the normalized principal weights are
$L^{-1/2}$ per end and the principal pole has factor
$L$. The remaining weight is exactly the sample
probability. The fixed-$L$ integrability argument
there applies also to the finite loop stencils and
cell average. Thus, writing $\mathrm{Av}$ for the
full sample average,
$$
 \delta_j=U_T-U_S+
     {\rm Av}\langle\Re{\rm tr}((Y_x-P_{x,1})G_x)\rangle .
$$
Here $U_T$ is the real trace of the averaged quadratic
term of $T_x$. Differentiating the cell identity in
(1) through degree two, then taking this real trace,
gives $2U_T=-|Y|_c^2$, with no independent-child
assumption. The mixed $P_{x,1}$ term is
$C_A I+O_J(1)$ by Paths §5, equally in each Weyl
block (the normalized trace of two gamma matrices
there is still the metric). Apply Tangent (1), (6)
to obtain
$$
              b_{T,j}=-\tfrac12 C_A I+2 C_A I+O_J(1+\sqrt I).
$$
This also proves the conclusion if the original
quadratic path term is large and negative. We have
cancelled it exactly. A single left variation in
(4) suffices and avoids any transpose rule for a
spin-dependent rectangular substitution.

Choose $L$ large enough that both readings in (5)
are at least $c\log L$ with $c>0$ fixed. At this
fixed ratio the changes $\delta_j$ and their full
amputated matrices are bounded uniformly over the
incoming widths by a constant allowed to depend on
$L$. The remaining issue is to implement the
comparison using the **actual** wave and the full
coefficient array, including the terms that return
to the pole after more than one step.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
