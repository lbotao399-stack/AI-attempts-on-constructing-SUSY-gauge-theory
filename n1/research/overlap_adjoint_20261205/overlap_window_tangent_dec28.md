# Choosing the first derivative of a measured gluino row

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

* [Comparison (5)](overlap_window_rows_dec28.md)
  **b11e4cf115877af6003019e9922ba34fba8ebaf1**.
* [Kernels §§1–3](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Fixed order §1](overlap_order_limits_dec26.md)
  **3d5c89f9b1486d69f80da15a82b4fbf4979b3406**.
* [Four-axis running §§2–3](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Covariance (1)–(4)](overlap_deletion_covariance_dec28.md)
  **89b056b1ff0df60f4d5663dd315b5c505665f604**.
* [Tree (3)–(5)](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Green §§1–3](overlap_deletion_green_dec28.md)
  **9d63e063d0ffb3567f7f126d66a94dd990c681e0**.
* [Paths §§1–3 and 5](overlap_deletion_paths_dec28.md)
  **3308648c375533967c902e642faf16c92fb9cc40**.
* [Step §4](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Gauge §§1–3](overlap_window_gauge_dec25.md)
  **25bba83cdbfe256887b59afe61ea52c6561beb53**.
* [Lifts §§1–2](overlap_occupied_lifts_dec24.md)
  **fe1f110e8e3131c4253062172201c54d73afc2d4**.

## 1. The step and its reference pole

Use $D_{\rm order}=5$, four fermion boxes, fixed gauge
smoothing order $J\ge6$. Constants $C_J$ in this note
are chosen before taking the ratio $L$ sufficiently large
as in Fixed order. We use the freedom to impose finitely
many more such requirements. The size of the delay may
depend on $L$ and on $h$. No limit in $L$ is taken in a
physical expectation.

Use the cover, the original stationary Taylor calculation
at a step $j+1\to j$, the flat incoming reference at that
step and the unit joint conditional covariance of Covariance.
Write $K$ for the **tree** centered pair, charge matrix
removed, with its variations. In this note $S$ denotes
the original rectangular row in counting coordinates
without the wave. At $y$ it is $L^{3/2}$ times the average
of the transports $P_x$ from $x=Ly+u+r$ to the coarse
frame at $y$. Here $r$ is uniform in the centered cell,
$u$ is the sum of three more independent such displacements,
and we also average over the coordinate orders. Each $P_x$
includes the root frame $\Phi_y$ in joint coordinates.
The transport law uses adjoint links. We work first
at $y=0$ without winding.

We detail the fixed-order use of Tree, Green and Paths,
which there also allow changing orders with the fermion
box count tied to the gauge index.

* Covariance and the estimates of the auxiliary gauge
  Hessian use the fixed $J$, independently of the spin boxes.
  For the spinor in Tree §§3–4 one needs the flat analytic
  bounds, a unique principal pole with leading coefficient
  $-2\mathrm i\slashed p/|p|^2$ in $K_0$, and the scaled
  row bounds. The flat estimates are exactly the fixed
  $m=4$ case of Kernels §§1–3 and its free band formula
  (the incoming width includes one). In particular
  $B_0=(1-K_0)^{-1}$ has a fixed strip and the other
  scaled fine inverses in Tree (4) cost $C_J/(1+|l|)$
  at alias $l\ne0$. The row and column probability sums
  are $1,L^{-4}$, paths have length at most $8L$ and
  smooth input derivatives through order two are bounded
  by Covariance §4. Thus the two scaled off-diagonal
  norms in (4) are bounded, and are $1,-1$ on the principal
  alias at zero. The strip argument and $C_J L^{1-2k}$
  inherited estimates of Tree §4 give Tree (5) at every
  step with one fixed pair of rates. No estimate for the
  clover is needed.
* In Green §3 one uses precisely these bounds. In Paths
  §5 the alias zero of order four kills the at most two
  exterior poles also after one differentiation. The
  averaging properties used in Paths §§2–3 hold with
  these four boxes, including exactly uniform residue
  weights and path lengths bounded by $8L$. Thus in the
  notation $I=\log L/(8\pi^2)$ and $C_A=8$, the
  fractional pole from **both** variations on $K$ is
  $-C_A I+O_J(1)$, and half the fractional pole change
  in $S K S^T$ is
  $$
               b_X=U_S+\tfrac12 C_A I+O_J(1).                     \tag{1}
  $$
  Here $U_S$ is the real normalized trace of the averaged
  homogeneous quadratic term of $P_x$ in these coordinates.
  All such terms below include their Taylor factorial.
  A scalar trace is divided by the spin-color dimension.
  The sign of the pole is the one in Green (5).
  Reflection of one axis interchanges the Weyl blocks.
  Equivalently the full trace of the two-ended change
  divides equally between ends by skewness, and between
  chiralities by signed permutations of the flat data.

Let $G_x$ be the open response of Green (3) acting on
an incoming soft amplitude after division by the
exterior $K_0$ on its right. It maps that spin-color
amplitude to $x$ and is linear in the fine link tangent
$a$. Its small-momentum symbol on $a_\nu(k)=X$ is
$$
             \mathrm i\slashed k\gamma_\nu\,
                      \operatorname{ad}X/|k|^2+O_J(1).
$$
The error is bounded throughout the zone with centered
representatives. In particular variation of a row on
the **left** is contracted with $G_x$ in that order.

## 2. An exact gradient identity

Use the tangents $(a,\chi)$ of November (9.5)–(9.6),
writing $\chi$ also for its action on adjoint color.
Define a translation convolution $R$ from fine links
to endomorphisms at fine sites by its symbol on
the $\nu,X$ argument. For $d_\nu=e^{\mathrm i k_\nu}-1$
and $k\ne0$ set
$$
 R_\nu(k;X)=
  \frac{-\overline{d_\nu}\,1+
          \sum_{\rho\ne\nu} \gamma_\rho\gamma_\nu d_\rho}
       {\sum_\lambda |d_\lambda|^2}\,\operatorname{ad}X .           \tag{2}
$$
At zero set its value to zero. Then $R(-d v)=\operatorname{ad}v$
at every nonzero frequency, by Clifford anticommutation.
The real position kernels commute with the two Weyl
quaternionic structures in the sense of Lifts. Indeed
the difference kernels are real in position and the
even Clifford products commute with the spin pairing.
Moreover $R-G$ has bounded symbol, since (2) has exactly
the indicated leading symbol. Its size away from zero
is uniformly bounded by the sine denominator estimate.

For an endomorphism let $*$ be the Hermitian adjoint
**at its site**, taken on the real tangent before
complexifying. Let $Q$ be the centered frame average
$Q_{\rm box}$ of November (9.5), acting entrywise. For a
single sample set
$$
                  H_x=\chi_y+R_x(a)^*-(Q R(a)^*)_y .               \tag{3}
$$
At a fine gauge change $(a,\chi)=(-d v,-Qv)$ it gives
$-\operatorname{ad}v_x$. The constant mode works too,
since the two $R$ terms enter as a difference and the
frame supplies the constant. Under a left coarse rotation
at $y$ it has the same derivative as $P_x$. Thus
$H_x-P_{x,1}$ is independent of $\chi$ and annihilates
fine gradients. In particular a correction with this
derivative can be based on curvature alone. Formula (2)
is used to **design the tangent**. There is no massless
convolution in the measured row constructed below.

## 3. Bounds in the unit conditional covariance

Write $\langle\cdot\rangle$ for the joint Gaussian at
zero coarse field in §1. Define the squared norm of a
random matrix family $A$ by
$$
                   |A|_c^2=
         {\rm Av}_{u,r,\pi}\langle{\rm tr}(A_x A_x^*)\rangle ,
$$
with the normalized trace on either Weyl block. Include
the color sum using the link metric $-\operatorname{Tr}(XY)/2$.
Then
$$
 \begin{aligned}
 |R|_c^2&=4 C_A I+O_J(1),&
 |G-R|_c&\le C_J,\\
 |H-R^*|_c&\le C_J,&
 |{\rm Av}_r R_{Ly+u+r}|_c&\le C_J .                             \tag{4}
 \end{aligned}
$$
The last average is replicated on all $r$ at the fixed $u$.
Here and below $O_J(1)$ is uniform over the incoming widths.

First take $Q_{\rm aux}^{-1}\oplus1$ of Covariance. Its
fine norm at frequency $k$ is bounded by
$C_J/(|k|^2+\mu^2)$, $\mu=L^{-1}$. In the annulus
$C_*\mu\le|k|\le r_*$ it is
$|k|^{-2}$ times the identity with relative error in
operator norm $O_J(|k|+\mu^2/|k|^2)$ by Green §2.
For each $\nu$, the leading spin matrix
$\mathrm i\slashed k\gamma_\nu$ times its adjoint
is $|k|^2$ on either block. The sum over colors is
$C_A$. Thus the integral for the first squared norm has
leading term $4 C_A I$, the annulus error costing
$C_J$ by radial integration. The ball $|k|\le C_*\mu$
costs at most $C_J L^2\int_0^{C_*\mu}r\,dr$ and
the outer zone costs $C_J$. The bounded difference
symbol for $G-R$ gives a bounded squared integral.

For a translated centered cell or the weights of $Q$,
let $w$ be the averaging coefficients. Their sum is one
and $\sum w^2\le C_J L^{-4}$ by the box construction.
The squared norm of $\sum w R$ on the ball $|k|\le\mu$
is already bounded as above. On the complement use
$C_J\mu^{-4}\int|\widehat w|^2\,d^4 k/(2\pi)^4\le C_J$
by Parseval. The frame itself has bounded variance.

For the change to the joint inverse, on each cell fiber
$p$ use the product factorization of Covariance (2).
In counting coordinates each fine endpoint map $D$
has $\|D\|_{\rm HS}^2\le C_J L^2$ by its residue
evaluation estimate. Multiplication by either $R$ or
$G$ on all fine aliases costs at most
$C_J L(1+|p|^{-1})$. Hence
$$
     L^{-4}\|R D\|_{\rm HS}^2\le C_J(1+|p|^{-2}) .
$$
The same bound holds for $G$, $R-G$, and adjoints at
the output site, with conjugate momenta when needed.
It applies after averaging over sampled sites because
their mass on each residue is exactly $L^{-4}$.
For an output average with weights $w$ it suffices
that the folded absolute weight per residue be bounded
by $C_J L^{-4}$, true of both such stencils. Use Jensen
on those weights. A frame endpoint has bounded evaluation.
Apply Cauchy–Schwarz to the two maps in each product
and integrate $p$ over the cell zone. This changes
each of the squared readings by $O_J(1)$. The last two
bounds of (4) follow by the triangle inequality and (3).

## 4. Finite loop realization at first order

Fix $L$. There is a translated finite real combination
$F_x$ of elementary fine curls, with coefficients acting
by adjoint color and even spin matrices, such that
$$
                    |P_1+F-R^*|_c\le C_J .                        \tag{5}
$$
To see this, approximate $H_x-P_{x,1}$ with error at
most one in the norm of §3. There are finitely many
samples at the fixed ratio. At each one the coefficient
is square integrable in fine momentum, including the
integrable square pole in four dimensions. On the
orthogonal complement of $d$ the curl $a\mapsto d\wedge a$
has a left inverse $(d^*\lrcorner\,\cdot\,)/|d|^2$,
where contraction uses the conjugated components.
Insert it after cutting out a small ball around zero.
We can do so by the gradient identity in §2. The error
on the ball tends to zero in Lebesgue square norm. The
resulting multiplier on curls is square integrable and
can be approximated by trigonometric polynomials. At
fixed $L$ the whole joint covariance is bounded by $C_L$
in counting coordinates uniformly in the histories,
by the $M$ estimate of Covariance. Thus the approximation
works in the asserted norm for all steps at once.
Take real position coefficients, paired spin choices
and, if desired, average over the finite signed orbit
of the samples with the spin transformations. For this
last option approximate the corresponding transforms
of (2) on the orbit. Their common leading symbol and
gradient identity give the same bounds (4)–(5) by
convexity, including when bond origins are reversed.
All finite supports and absolute sums may depend on
$L$. The construction uses the fixed frame stencil $Q$
and the original $P_{x,1}$, with no choice depending on
a sampled background.

Finally remove the Hermitian part of the mean derivative
on each cell, at fixed $u,\pi$, defining
$$
 Y_x=P_{x,1}+F_x-\operatorname{Herm}
               {\rm Av}_r(P_{1}+F).
$$
By the last bound in (4), Jensen and (5),
$|Y-R^*|_c\le C_J$. Completing the square gives
$$
 {\rm Av}\langle \Re{\rm tr}(Y_x G_x)\rangle-\tfrac12 |Y|_c^2
    =\tfrac12|G|_c^2-\tfrac12|Y-G^*|_c^2
    =2 C_A I+O_J(1+\sqrt I).                                      \tag{6}
$$
This calculation explains why an isometry of a **whole
cell row** is useful. Imposing unitarity separately on
each child would remove part of the desired derivative.
The finite comparison must still realize the isometry,
fit the stationary jets and be propagated through the
original marked integral.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
