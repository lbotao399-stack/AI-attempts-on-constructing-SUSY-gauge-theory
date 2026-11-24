# Which Wilson input parameters the integrated Hessians control

At the canonical [40-point C12 review](../../../milestones/connected40_ledger_review.md), Wilson C11, C12 and C13 are complete at their stated scopes. The actual one-step gauge response and conditioned second scalar now satisfy [the kinetic and inverse bounds](integrated_kinetic_bound.md). The true first-output lifted Majorana quadratic and its inverse satisfy [the curved two-layer estimates](next_fermion_precision.md). These statements include the fine scalar integration and the nonzero signed mass window.

## Any prescribed fixed retained fermion radius

The [canonical mixed input (12), (26)](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md) uses a fixed $h_{\rm fine}=\sqrt{2\Lambda}+\Lambda(432\sqrt3+1)+1$, where $\Lambda\ge1$ is a previously fixed guarded inverse constant. The first-output retained radius can be increased from two to any prescribed finite $H\ge2$, including this value. Indeed at zero original sources the unintegrated relative retained potential in the first-block [reference construction](../compact_whitening/budget.md) is the difference of two quadratics in the retained spinor, one at the compact field and one at the center. Its short and long absolute root norms at $H$ are the radius-two norms times $(H/2)^2$. In the all-good sector the short difference still costs $C_H g r$ per original small neighborhood and the tail costs $C_H e^{-a_0 N/2}$ at cutoff $N$, with $a_0>0$ the original compact inverse support exponent. The external central quadratic is kept in full before the relative expansion. In the rough sector increase the per-collar exponential budget by the same finite bound on the unrestricted short potential times its true neighborhood multiplicity. Increasing $r^2$ by that extra cost per bad center times $2/a_*$ retains the marked bound $C b g^8$; $r^2$ is still bounded by a polynomial in $T=1+\log(1/g)$. Here $a_*>0$ is the radial decay exponent and $b^{-1}\le CT^8$ is the final support scale. For the conditionally twice-lifted construction use the common Wick estimate with its shifted-mean bound multiplied by $H/2$; the two-leg good and rough costs increase by at most a fixed factor depending on $H$. These are the complete original compensators and include the scalar after all matchings. Taking $g$ sufficiently small depending on this prescribed $H$, the identical marked-tree and Cauchy estimates give
$$
 \|[\log\rho_{\rm out}]_{\deg\chi\ge4}\|_{b,H}
   +\|[\log\widetilde\rho]_{\deg\chi\ge4}\|_{b,H}
 \le C_H g T^{d_H} .
$$
The estimate holds through two real coarse gauge derivatives on their respective small-curvature tubes. Increasing the fixed coefficient radius changes bounds on polynomials and leaves the physical Majorana normalization unchanged.

## Remaining inequalities for C15

The next mixed-input theorem §3 requires, after the actual reference, all running scalar and derivative/mass/curvature rows and the exact compensator are accounted for, one residual interaction on the same step satisfying
$$
 \|\text{remaining interaction}\|_{{\rm GOOD},1024a,r,h_{\rm fine},r_\eta}
       \le\epsilon_V\le\epsilon_{\rm P}/27,qquad
 \|\text{remaining interaction}\|_{{\rm global},1024a,h_{\rm fine},r_\eta}
       \le B_V .
$$
The fixed $a>0$ is the support exponent parameter, $r>0$ the independent fine gauge Taylor radius, $r_\eta>0$ the inherited original source radius, and $B_V$ the previously selected full-compact coefficient cap. Its GOOD norm sums every Taylor degree at that fixed radius; its global norm sums separate coefficient suprema over the full compact gauge cycle and guarded contour. The first current estimates give $b(g)$ and coarse radii of order $1/v^2$ for all-good and $g^2/v^2$ for unrestricted contributions, with $v\le CT^4$. They give two real derivatives with uniform small errors. They do not majorize the displayed norms at fixed $1024a$ and $r$. For example a rooted bound $\sum_n e^{bn}|c_n|\le1$ with $b<1024a$ allows $c_n=e^{-bn}/(2n^2)$, whose $1024a$ norm diverges. The global compact coefficient cap, the fixed inherited source-map budget $N_\eta\le \epsilon_{\rm P}/(2187 C_s)$ in (26), and the complete remaining nonlinear scalar after matching the running rows must also be established on the actual output. A weak real-tube Hessian/force comparison supplies none of these stronger suprema. This example distinguishes the norms without asserting that the physical output fails the fixed bounds.

The partial [signed physical normalization estimate](../wilson/signed_window/smooth_box_gauge_law.md) requires $m\ge-(1-\eta)d_0(\beta)$ for a fixed $0<\eta<1$. At the logarithmic thermal refinement, [the physical one-loop comparison](../wilson/mass_root/physical_one_loop.md) bounds the leading magnitude of the negative one-step scalar mass root below by $27g^2/13888$, whereas $d_0/g^2<1/55296$. Thus that root lies outside even $m+d_0>0$ for sufficiently large cutoffs. Identifying the interacting critical mass and controlling the source/composite normalization there remain the independent C14 prerequisite. C15 retains zero additional points.
