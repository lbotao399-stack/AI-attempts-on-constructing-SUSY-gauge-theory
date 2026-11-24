# A spatial transfer comparison for the full signed static partition

Take the isotropic canonical thermal Wilson–Majorana theory, $|m|\le1/2592$, $\beta>0$, temporal fermions antiperiodic and all spatial fermions periodic. For any spatial direction $r$, let $Z^{(r,-)}_m$ be the partition with an additional antiperiodic fermion seam in $r$, keeping the same original temporal seam, orientations, compact gauge integral and bare parameters. For $q$ static adjoints at any specified sites the full static trace satisfies
$$
 0\le\frac{Z_{\rm static}}{Z_T}
 \le 3^q\min_{r=1,2,3}\frac{Z^{(r,-)}_m}{Z_m},
 \qquad Z_T=(2\kappa)^{6V} Z_m .                                      \tag{1}
$$
The numerator on the left is the trace in the [original static-charge convention](../../../stage35_followup_20261124/sources/static_charge_partition_bound.md), with the hopping-normalized transfer, so the two sides have the same normalization. Each ratio on the right is finite and at least one.

To prove (1), take the positive transfer perpendicular to the $r$-slices. A proper hypercubic rotation taking this direction to the time axis preserves the spinor action and its oriented Berezin measure. The old antiperiodic temporal seam is now a fixed minus sign on the corresponding spatial hopping across that cut. The spatial one-particle shifts are still unitary. The bounds $1+m\le B_m\le7+m$, positivity of the complete slice Fock density, electric convolution and local Gauss projection in the [thermal transfer construction](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) all continue to hold. Write $T_r$ for this positive physical transfer, $N_r$ for its period and $(-1)^{\mathsf F}$ for its unitary Fock parity. The complete Gaussian density is even. Periodic versus antiperiodic closure in the transfer direction gives exactly
$$
 (2\kappa)^{6V}Z_m=\operatorname{Tr}[(-1)^{\mathsf F}T_r^{N_r}],
 \qquad
 (2\kappa)^{6V}Z_m^{(r,-)}=\operatorname{Tr}T_r^{N_r}.                  \tag{2}
$$
The first trace is strictly positive by transfer in the original thermal direction. The second dominates it by the spectral theorem. In particular the unknown factor in (1) is exactly the reciprocal spatial-transfer thermal mean of Fock parity.

The group projection that defines the original static sector multiplies the original integral by one adjoint character of the full temporal holonomy at each charged site. That closed loop lies in a single $r$-slice: its fundamental temporal links are spatial links in this transfer. Thus its adjoint character is gauge-invariant slice multiplication of norm three. Group the characters on the same $r$-slice and keep every resulting operator in order in (2)'s first trace. The unitary parity has norm one and commutes with the transfer and these multiplications. Schatten Hölder, with positive-gap exponents $N_r$ divided by each gap, bounds the absolute numerator by $3^q\operatorname{Tr}T_r^{N_r}$. The original thermal static projector gives its nonnegative sign. This proves (1), with every charged degree and static position retained. If an additional spatial antiperiodic seam is physically chosen in direction $r$, (2) in that direction is already an ordinary trace and the full adjoint-static ratio is at most $3^q$ throughout the signed interval.

## Quantitative comparison on the originally specified torus

Let $A_r$ be the number of spatial bonds crossing the chosen $r$-seam in one *original* time slice. When the two remaining spatial periods are $N_i,N_j$, $A_r=N_iN_j$. Replace the forward and reverse hopping matrices on those bonds by their original periodic values times a real parameter $u\in[-1,1]$. The endpoints $u=1,-1$ give $Z_m,Z_m^{(r,-)}$. For every intermediate $u$, the spatial shifts in the original thermal construction are contractions, preserve gauge covariance and have the same transposed inverse-direction pairing in the Wilson matrix. The derivation of the [canonical row norm](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md) uses only the bounds on these shifts, $1+m\le B_m\le 7+m$, and the norm bound three on the spatial pairing matrix. It gives the same complete coincident two-row constant $18145/81$ and a strictly positive ordinary thermal partition $Z_m(u)$.

Differentiate the original canonical quadratic action $\lambda^TC D_W\lambda/2$ in $u$. For one directed seam bond its Wilson hopping spin projector $(1\pm\gamma_r)/2$ has rank two and norm one, and the color transport is orthogonal of dimension three. The product with the unitary charge matrix has six singular values one. It gives six pairs of unit coefficient rows, times the action factor $1/2$. Each unoriented bond gives both directed terms, each within a single original time slice. Apply the coincident source bound on the full gauge-invariant sum before restriction to the physical space. Consequently
$$
 |\partial_u\log Z_m(u)|
 \le 6\,\frac{18145}{81}\,N_t A_r .
$$
Integration from $-1$ to $1$, and (2) at the endpoints, give
$$
 1\le\frac{Z_m^{(r,-)}}{Z_m}
 \le\exp\!\left(12\,\frac{18145}{81}N_t A_r\right).                   \tag{3}
$$
For $m=-\delta$ this provides a second rigorous estimate alongside the [global mass comparison](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md):
$$
 \frac{Z_{\rm static}}{Z_T}
 \le 3^q\min\!\left\{(1-\delta)^{-6V},
    \exp\!\left(12\,\frac{18145}{81}N_t\min_r A_r\right)\right\}.       \tag{4}
$$
Both comparisons use the physical denominator. The second bound grows with the area of the spin seam. Equation (1) reduces the full signed charge problem to a separate physical spin-structure ratio; (3) alone gives no uniform bound on a fixed-aspect four-dimensional refinement.

For the actual flat Wilson background, a spin-seam ratio uniformly bounded on *all* rectangular boxes cannot be established pointwise. To see this, diagonalize the original fine Wilson matrix in momentum, with antiperiodic $p_0$ and periodic transverse $p_i,p_j$. Set $B=1+m+\sum_{\mu\ne r}(1-\cos p_\mu)>0$ for these three perpendicular momenta. The one-color spin determinant at $p_r$ is the square of $B^2+1+\sum_{\mu\ne r}\sin^2p_\mu-2B\cos p_r$. The positive oriented adjoint Pfaffian therefore gives the product of the cubes of these scalars over all momenta. Write $T_{N_r}$ for the Chebyshev polynomial of the first kind and $z=(B^2+1+\sum_{\mu\ne r}\sin^2p_\mu)/(2B)$. Then $1<z<6$ in the transfer interval: equality at one requires $B=1$ and all perpendicular sines zero; antiperiodic time then forces $p_0=\pi$ if its sine vanishes, giving $B\ge3-1/2592$. The upper bound follows from $B\le7+1/2592$ and $B\ge1-1/2592$. The exact periodic and antiperiodic root products of $z-\cos p_r$ give the flat Pfaffian ratio
$$
 \prod_{p_0,p_i,p_j}
 \left(\frac{T_{N_r}(z)+1}{T_{N_r}(z)-1}\right)^3
 \ge
 \left(\frac{T_{N_r}(6)+1}{T_{N_r}(6)-1}\right)^{3N_t A_r}.             \tag{5}
$$
At fixed $N_r,N_t$ the right side diverges with the transverse area. This is an exact full spin-color result for one original background. For the fully integrated four-dimensional fixed-aspect problem the ratio in (1) remains open.
