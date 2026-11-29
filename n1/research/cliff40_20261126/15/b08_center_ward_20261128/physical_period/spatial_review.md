# Spatial holonomy bound and both endpoint certificates

OpenAI Codex, independent scientific review, 29 November 2026.

At a site $x$, take the four based plaquette loops in each of the three spatial planes. Write $(w,v)$ for the unit quaternion of any one of the twelve loops and $R$ for its adjoint colour rotation. For a complex colour vector $u$,

$$
\|(1-R)u\|^2
=u^*(2I-R-R^T)u
=4u^*(|v|^2 I-vv^T)u.
$$

With $S=\sum_{\rm loops}vv^T$ and ordered eigenvalues $s_1\ge s_2\ge s_3\ge0$, the smallest eigenvalue of the sum of these twelve quadratic forms is $4(s_2+s_3)$. Let $e_2(S)=s_1s_2+s_1s_3+s_2s_3$. Then

$$
(s_2+s_3)\operatorname{tr}S-e_2(S)=s_2^2+s_2s_3+s_3^2\ge0.
$$

Use zero as the lower bound when $\operatorname{tr}S=0$. Apply the inequality to each spin component of a lattice spinor $\psi$. Around each loop, $\psi(x)-R\psi(x)$ is the telescoping sum of the four transported edge differences. All transports preserve norm. Cauchy–Schwarz thus costs a factor four in the squared norm. Each spatial edge belongs to four spatial plaquettes, two for each transverse spatial direction. Each plaquette contributes one loop per corner, with one occurrence of that edge in every loop. In the sum over sites, each edge occurs $4\cdot4=16$ times. Its norm is unchanged when followed in reverse. Therefore, for the covariant shifts $T_\mu$,

$$
4\min_x\frac{e_2(S(x))}{\operatorname{tr}S(x)}\,\|\psi\|^2
\le 64\sum_{\mu=1}^3\|(1-T_\mu)\psi\|^2.
$$

The Hermitian part of $D_W(0)$ has quadratic form $\frac12\sum_{\mu=0}^3\|(1-T_\mu)\psi\|^2$. Dropping the temporal summand proves the implemented lower bound

$$
g=\min_x\frac{e_2(S(x))}{32\operatorname{tr}S(x)}.
$$

It holds after arbitrary simultaneous replacements of the temporal links. For every real mass $m$ with $m+g>0$, the least singular value of $D_W(m)$ is at least $m+g$. When $g>1/2592$ this includes the entire original mass cap. The oriented real Pfaffian stays positive there on this fixed spatial field: continuation in mass to arbitrarily large positive $m$ cannot encounter a zero, and its leading coefficient in the original orientation is positive. The scalar $g$ gives a sufficient condition on a spatial field. Spatial links with commuting holonomies in one colour direction give $e_2(S)=0$ and are allowed by the gauge integral.

The code in [spatial_gap.hpp](spatial_gap.hpp) computes the three diagonal entries and three distinct off-diagonal entries of $S$ after normalizing each stored spatial link. It sums the three principal minors for $e_2$, divides a positive lower endpoint by an upward-rounded $32\operatorname{tr}S$ upper bound, rounds down and takes the minimum over all sites. If the intervals do not establish positivity, the local lower bound is zero. The ceiling of one used in the minimum is harmless since $e_2(S)\le(\operatorname{tr}S)^2/3$ and $\operatorname{tr}S\le12$. The [residual postpass](certify.hpp) inserts the signed mass in the exact Dirac diagonal, adds a downward enclosure of the same mass to the certified spatial lower bound and rounds the reciprocal upwards. Both projected endpoint readouts therefore inherit the per-column residual estimate proved in [the positive-mass review](certify.md). The executable computes readout certificates at the two named endpoints.

**Independent checks.** The checked rational fixture yields $g=1/8$. With its nonunit stored representatives and site gauge transform, the period-three negative-endpoint replay and the period-four positive-endpoint OpenMP replay enclosed all four exact residual norms and all six exact trace values. I separately enumerated unbased positive spatial plaquettes, rotated each loop at its four corners, and formed every $vv^T$ over the rationals on nonhomogeneous periods 3 and 4. This enumeration gave 16 occurrences for each of 243 and 768 spatial edges, respectively. The C++ lower bound was within $10^{-13}$ from below of the exact minimum on both fields. Replacing every temporal link by the identity preserved both hexadecimal lower bounds exactly. The fields used Python's `random.Random(29)`, restarted for each period, with the four raw components chosen independently from $(-3,-2,2,3)/8$ in the driver's site, direction and quaternion order. For an integer plaquette product, its three vector components give the normalized $vv^T$ by dividing their outer product by the squared norm of the entire integer quaternion. [Rational endpoint replay](certify_check.py)
