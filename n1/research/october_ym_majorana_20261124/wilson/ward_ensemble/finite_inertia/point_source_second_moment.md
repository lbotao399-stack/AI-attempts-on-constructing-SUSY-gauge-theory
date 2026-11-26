# The full point-source inverse has infinite second moment in the two thermal mass intervals

Fix either $|m+3/4|\le2^{-16}$ or $|m+7/8|\le2^{-16}$ and any finite Wilson stiffness $\beta\ge0$ on the $6^4$ thermal torus. Let $J_x$ insert the twelve unit spin-color columns at the site $x$, and let $P$ be the bare Majorana Pfaffian divided by the Pfaffian of the unitary charge matrix. At each origin, under the Wilson probability weighted by $|P|$,
$$
\mathbb E_{|P|}\|D_W^{-1}J_x\|_F<\infty,
\qquad
\mathbb E_{|P|}\|D_W^{-1}J_x\|_F^2=\infty.
$$
Both statements continue to hold after prescribing the output of any finite sequence of compatible October gauge steps at finite stiffness. The Frobenius norm sums over all sinks and all twelve source columns. A particular clover-projected Ward contraction can remove the singular directions and requires its own overlap calculation.

**Regular zero in field space.** The [certified sign balls](README.md) give open sets of both signs at this same mass. Fix a spanning tree to the identity. Translate each of the 3889 independent remaining Haar coordinates of the identity ball to the corresponding negative center by left multiplication, one link at a time. The sweep here is a path in field space. The rooted Pfaffian is real analytic and nonzero at identity, so its zero set has Haar measure zero. Each of the finitely many intermediate endpoint maps preserves Haar measure. Some path with all endpoints nonsingular therefore has consecutive endpoints of opposite sign.

Extend that single varying link along its complete adjoint rotation circle and write $z=e^{i\phi}$ for its rotation phase. In each of its forward and backward Wilson hops the $z$ and $z^{-1}$ coefficients have one-dimensional color range and rank-two spin projection. Thus in $D_W=A_0+zA_1+z^{-1}A_{-1}$ one has $\operatorname{rank}A_1,\operatorname{rank}A_{-1}\le4$. Column multilinearity bounds the Laurent degree of $\det D_W$ on either side by four. By its matching expansion $P$ is a Laurent polynomial, and $P^2=\det D_W$. Hence $z^2P(z)$ has degree at most four. A real periodic function attaining both signs has at least two distinct odd-order zeroes on its circle. Two orders at least three would exceed degree four. At some zero the link derivative of $P$ is nonzero. If the skew matrix had corank at least four, all two-row Pfaffian cofactors would vanish and so would that derivative. Its complex nullity at this zero is precisely two.

**Inverse moments.** Near the regular zero use $P$ itself as one real coordinate. Haar volume has a smooth positive density in the new coordinates. Shrink to a compact transverse box. The smallest singular value $\sigma_{\min}(D_W)$ is bounded above by $C|P|$ there, by smoothness of the matrix, the vanishing at $P=0$, and the singular-value Lipschitz inequality. The Wilson density is bounded below by a positive constant. Thus at every $s\ge2$ the unnormalized absolute-Pfaffian inverse moment dominates a positive constant times $\int_0^\delta t^{1-s}\,dt=\infty$. Under the pure Wilson measure the same proof gives divergence for $s\ge1$. The corresponding inverse powers of $|P|$ diverge at these same thresholds.

The unitary skew normal form of the full $15552$-dimensional charge matrix times $D_W$ has 7776 singular amplitudes in pairs. Hence $|P|/\sigma_{\min}\le\|D_W\|^{7775}$ on invertible fields. This bounds the first absolute inverse moment on the compact gauge space. For the second moment,
$$
\sum_{\substack{x\in(\mathbb Z/6\mathbb Z)^4\\\mathrm{source\ sites}}}\|D_W^{-1}J_x\|_F^2
=\|D_W^{-1}\|_F^2\ge\sigma_{\min}^{-2}.
$$
Each summand has the same expectation by translations of the Wilson law; translating the thermal seam merely conjugates by a unitary site sign. Each origin consequently has infinite second moment. The [two-sided October density bound](README.md#the-recovered-october-conditional-law) applies to the nonnegative truncated norm at each origin. Monotone convergence transfers divergence to every such prescribed output. The same upper comparison transfers finiteness of the first moment.

**A quantitative lower tail under pure Wilson probability.** Simultaneously left-translate the 3889 rooted coordinates along shortest unit-quaternion arcs from identity to their respective target coordinates, with parameter $t\in[0,1]$. The transformations preserve product Haar for each $t$. The maximum link chord varies by at most $\pi|\Delta t|$; the full Wilson operator thus varies by at most $8\pi|\Delta t|$. Each starting point in the radius-$2^{-20}$ identity ball reaches negative sign and hence a singular field. For $0<a\le 8\pi$ the set of $t$ with $\sigma_{\min}\le a$ has length at least $a/(8\pi)$. Integrate over those initial data and use Haar invariance. Since all 7776 Wilson prices lie in $[0,2]$, the normalized pure Wilson probability satisfies
$$
\mathbb P_{\rm Wilson}\{\sigma_{\min}\le a\}
\ge e^{-15552\beta}\left(\frac{8(2^{-20})^3}{3\pi^3}\right)^{3889}\frac{a}{8\pi}.
$$
The two charge-paired zero modes and the inverse-moment statements apply at fixed volume. The zero here varies the gauge links at a prescribed mass. [Independent AI derivation and checks](finite_sector_geometry_review.md)
