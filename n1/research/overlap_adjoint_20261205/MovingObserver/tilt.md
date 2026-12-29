# A local inverse moment with a strong-face weight

Use the [positive prescription](README.md). Work first at a fixed
selected period $d$ and on the last constant interval of
[Start (1)–(2)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
Write $y=x_N$, $a=a_N$, $m=a\rho$ and $a_j=aL^{N-j}$ for the
spacing at level $j$ through the fixed terminal stop $s$.
Here $0<\rho=L^{-\lceil\sqrt u\rceil}$ with
$u=\lceil N^\theta\rceil$ and $0<\theta<1$ on this plateau.
Write $P_N$ for a polynomial bound in $1+N$, increased a fixed
number of times as needed. All estimates in this file are uniform
in the chosen microscopic site. We keep the site fixed in each
application of the expansion.

## 1. Two tilted estimates

For a positive bare face $p$ take the fundamental chord
$r_p=\|1-U_p\|$, deficit $E_p=r_p^2/2$, and the original
$z=\beta_{\rm bare}+2\kappa$ including the collar slope.
For any **deterministic** set $D_0$ of positive faces, with
cardinality at most a fixed polynomial, use
[Windows §1](../../mass_gap_d01_rough_overlap_concentration_20261229/windows.md)
with
$$
 S_y=\exp((\log\log y)^2),\qquad \tau=y^{-1/2}S_y,\qquad
 Z_{D_0}=\exp\left(\frac{99}{100}z
   \sum_{\substack{p\in D_0,\ r_p\ge64\tau\\\mathrm{positive\ faces}}}E_p\right).
$$
For the original massless half-overlap $D$, use
$D_m=D+m(1-D)$ and $K_m=(1-D)D_m^{-1}$.
Let $\mathbb E_m$ use the probability law with a single
$p_m=\operatorname{Pf}(CD_m)$ and the full normalized auxiliary
history. For each unit microscopic spin-color coordinate row $f$,
in the original paired frame, we claim
$$
 \boxed{\displaystyle
  \mathbb E_m Z_{D_0}\le P_N,\qquad
  \mathbb E_m\!\left[ Z_{D_0}\|fK_m\|^2\right]\le P_N .}             \tag{1}
$$
The row here has no power of $a$. The factor $m$ in the complete
pair has to be recovered before division. A bound by the total
unfiltered output norm alone loses this factor.

## 2. The raw label and the scalar extraction

For chirality $\sigma$ at the site of $f$, insert the color sum $X$
of the signed pair of [Sites §1](../overlap_division_sites_dec24.md).
Use a single commuting square-zero variable for $X$, on the left
of the incoming centered list. By
[Source §§1–2](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
its unscaled vacuum reading is
$$
 p_m\,m \sum_{\substack{i=1,2,3\\\mathrm{adjoint\ colors}}}
                        \|f_i K_m\|^2 ,
$$
where $f_i$ takes the first spin coordinate in the selected pair.
The second coordinate gives the same norm by paired reality.
The terms are nonnegative at each link field. Keep the color sum
as a singlet up to the final bound.

Use the neutral face variables of
[Tilt §§2–3](../../mass_gap_d01_paired_cell_sampling_20261229/tilt.md)
at unit radii, with the larger threshold and fraction above.
Insert $1+\zeta_p(\exp(99zE_p/100)-1)$ once on the original owner
when $r_p\ge64\tau$. Keep every assignment and negative test.
In the [November startup](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
pp. 192–193 and [Startup §§2–4](../overlap_occupied_startup_dec24.md)
the failure price has the margin
$$
 E_p-b_f\tau r_p\ge(1-1/256)E_p\ge(99/100+1/200)E_p
$$
on these faces since $b_f<1/8$. Thus the per-flag exponential,
including the loss $2^{24k}$ for the subsets at $k$ flags, still
gives the hit bound $C\exp(-c S_y^2)$ for each designated face.
The sum of coefficients over face subsets is taken **after**
multiplying in the square-zero algebra. On the reassembled
integrand it gives exactly $Z_{D_0}$.

Use the mass expansion of
[Analytic §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
at radius $2\rho$ in the physical mass parameter. The increments
with mass but neither $X$ nor faces have per-root cost
$$
                          H_j\le P_N\rho a_j.                       \tag{2}
$$
Retain the **same** extracted numerical exponent $b_N$ of these
mass-only terms, together with the original vacuum normalization.
Every coefficient with an extra label is taken after this common
extraction. Setting the extra labels to zero recovers precisely
the calculation of Analytic, including the scalar correction on
a failed test. The mass names, divided out by the factorial of
their total order, have the Cauchy product majorant there, also
with the extra square-zero variables. Bounds below hold first
for any finite truncation, independently of its order.

## 3. A marked root, without multiplying by the volume

Root first at $X$ when present, next at a face if present,
and otherwise as in Analytic. Use the support and hit norms of
[Connected (1)–(3)](../overlap_division_connected_dec24.md),
[Local (2)](../overlap_division_local_dec24.md) and
[Regions §3](../../mass_gap_d01_localized_overlap_energy_20261229/regions.md).
Use the actual singlet linear estimate **for an assigned child
root**, including its newly extracted scalar, before summing
to its unique parent. Choose the allowed $L$ and delay so this
factor is at most $L^{-2}/4$. This follows from $C_J L^{-3}$
and the small remainder of Local (2) with the fixed-order
changes of Tilt §3. The first raw-list bound of Sites §2 may
instead cost a fixed factor once. The unmarked mass sum (2)
keeps its own running estimate.

Here are details for the simultaneous bounds. For $r=N-j$ steps
let $u_r$ be the sum over roots for entries with faces but no
$X$, with any mass degree, and $u_r^+$ its positive-mass-degree
part. Let $v_r,v_r^+$ be the corresponding costs with $X$,
allowing **any** face subset, including the empty one.
All these sums include absolute label coefficients. A bound
on an output includes its newly extracted scalars, which are
never inputs to a subsequent step. With $D_*=1+|D_0|$ there
are at most $D_*$ possible face roots, and one possible root
with $X$. At the bare end
$$
 u_0\le C D_* e^{-c S_y^2},\qquad v_0\le P_N,\qquad
 u_0^+=v_0^+=0 .
$$
Indeed the added mass and $X$ are independent left insertions in
the exponent before the first send. If the first send is included
in startup, its terms meeting a mass pay $P_N\rho a$ times
the corresponding input cost by the raw multilinear estimate
of [Local §1](../../mass_gap_d01_vanishing_sea_mass_20261229/local.md).
A radius $1/P_N$ may be used for $X$ and removed once at the end.

Write $w_r=u_r+v_r$ and $w_r^+=u_r^++v_r^+$.
For the nonlinear terms without $X$ use one face-bearing
occurrence. With $X$ there is exactly one occurrence containing
it. All other occurrences cost $u_r+H_j$ per root. Each hit
conversion uses the spare cover as in Connected §3. The factor
for the possible output roots is at most $D_*$, included in
$P_N$ below. There is no such factor on the linear part.
The sum over arities $k\ge2$ with a distinguished input
is bounded by
$$
 D_* w_r \sum_{\substack{k\ge2\\\mathrm{arities}}}
              k p^{k-1}(u_r+H_j)^{k-1}
 \le P_N w_r(u_r+H_j)
$$
when $p(u_r+H_j)\le1/2$, with $p\le P_N$ the step polynomial.
For $u$ alone replace $w$ by $u$. Thus $u_r\le L^{-2r}u_0$
up to the fixed raw constant and $w_r\le P_N L^{-2r}$,
since $P_N(u_0+\sup_j H_j)$ is eventually below every fixed
positive constant. This closes the smallness condition
inductively. No smallness of the undivided $v_0$ is needed.

For positive mass degree choose one occurrence carrying mass.
If it already carries a face or $X$, use $u_r^+$ or $v_r^+$.
Otherwise it costs $H_j$. For $u^+$ alone this gives
$$
 u_{r+1}^+\le \tfrac12 L^{-2}u_r^++P_N u_r H_j .
$$
The factor for choosing two occurrences costs at most $k^2$ in
the same convergent sum. Hence $u_r^+\le P_N\rho a_j$.
For $w^+$, a mass on an undistinguished face occurrence now
costs at most this last bound. We obtain
$$
 \begin{aligned}
 w_{r+1}^+&\le\tfrac12 L^{-2} w_r^+
                        +P_N L^{-2r}\rho a_j,\\
 w_r^+&\le P_N\rho a L^{-r}.
 \end{aligned}                                                     \tag{3}
$$
Indeed $a_j=aL^r$ and multiplying the first line by $L^{r+1}$
gives a geometric recursion of ratio $1/(2L)$.
The polynomials in the forcing terms are fixed before summing
the geometric series. This calculation keeps the mass-only
entries per root, even when their other positions range over
the full lattice.

## 4. Evaluation with one denominator

The scalars bearing faces but no $X$ have bounded total
absolute cost by the bound for $u_r$. Every extracted scalar
bearing $X$ contains a mass by charge two modulo four, since
all faces are neutral. By (3) their sum is at most $P_N\rho a$.
At $s$ the nonnumerical $X$ terms cost at most
$P_N(a/a_s)^2$, which is at most $P_N\rho a$ by
Start (2) at fixed $s$. The exponential and packing sum on this
fixed output cost a constant by Analytic §3. In a coefficient
containing $X$ there is exactly one such factor, scalar or
remaining entry. The mass-only numerical exponential has
already been removed. The absolute series thus converge in
the integrated norms at the stated radius. As in Analytic §3,
the formal coefficient identities give the finite readings.

The division uses
$|e^{-b_N(\rho)}\mathcal Z_m/\mathcal Z_0-1|\le P_N\rho$.
It costs at most two after the common extraction. The empty
and $X$ readings consequently give
$$
 \mathbb E_m Z_{D_0}\le P_N,\qquad
 m\,\mathbb E_m[Z_{D_0}\|f K_m\|^2]\le P_N\rho a .
$$
This proves (1). Neither a global energy bound on a field nor
a comparison of the uncompensated vacuum integrals occurs here.
