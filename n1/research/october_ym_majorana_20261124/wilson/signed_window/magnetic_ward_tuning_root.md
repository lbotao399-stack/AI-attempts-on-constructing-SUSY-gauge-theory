# A two-current magnetic Ward zero at physical logarithmic gauge running

Use the original [Wilson point-split currents and mass insertion](../mass_root/separated_point_split_ward_mass.md) on the cubic thermal $N^4$ lattice, $g^2=K/\log N$, $K>0$. Keep all three spatial divergences of the magnetic terms in both point-split currents and all three magnetic planes in the mass insertion. As spectator take the $12$ component of the original magnetic gluino-glue at zero. Each clover is divided by $g$. Put the sink at $R e_3$ on the same fine time slice. Project the two-current equation $s+zt'=b h$ by the spin trace divided by four against $I$ and $\gamma_3$, as in the original two-projection convention with the separation axis changed. Here $s,t'$ are the two projected backward divergences and $h$ the actual magnetic mass-insertion projections, normalized to the original signed vacuum.

There is a common $L_N\to\infty$, $L_N\le\sqrt N$, such that for every $R=R_N\to\infty$, $R\le L_N$, and $m=\tau/R$ with $|\tau|\le1$, the fitted pair is defined eventually and obeys

$$
 \sup_{|\tau|\le1}\left(|z-1/2|+|Rb-\tau|\right)\longrightarrow0.
$$

In particular every sufficiently large original signed theory on this refinement has a real bare mass in $[-1/R,1/R]$ solving $b=0$. Every such solution obeys $R m\to0$. The temporal and electric pieces of the full supersymmetry Ward equation and its fixed physical separation retain separate requirements. The spatial distance here is $R/N$ in units of the physical torus side.

**Fixed masses and the true magnetic source.** The [signed pressure comparison](fixed_negative_mass_pressure.md) and its [spectral-order refinement](fixed_negative_mass_pressure_review.md) still hold with any real bounded finite-patch spatial curvature test summed over all spatial and temporal translates and added to the action with fixed coefficient. Indeed the added gauge multiplication commutes with every controlled Fock color rotation and remains in the positive spatial multiplier throughout the min–max comparison. In the lower pure comparison its integrand is pointwise positive; restoring the unslacked temporal stiffness lowers it. The original pure law with this test has mean Wilson defect $O(1/\beta)$ per plaquette: lowering all plaquette stiffnesses by half costs at most twice the test supremum per translate beyond the pure pressure cost, while holding its arguments, including their scale $\sqrt\beta$, fixed. Translation invariance bounds the mean in each specified orientation by the sum of the six positive means. The upper comparison includes the same test and the bounded-per-site norm tilt in its pure law. Thus the additive fermionic pressure is the same flat constant with or without the test, at each fixed negative as well as positive mass in the compact transfer interval. The same proof allows spatial plaquette stiffness $(1+t)\beta$, $|t|\le1/2$, with temporal stiffness $\beta$; the mean-defect comparison is unchanged up to fixed constants.

The positive one-slice Schatten secant argument in the [spatial curvature law](signed_spatial_curvature_law.md) now proves convergence of its fixed rooted spatial curvature vectors to the same three-color lattice Maxwell law for every convergent mass sequence in this interval. The spatial-stiffness secants in the [mean plaquette theorem](physical_plaquette_coefficient.md) give $\beta\langle1-q_P\rangle\to3/4$ for each spatial plaquette, with $q_P$ its real quaternion coordinate. The remaining quaternion vector $v_P$ satisfies $\beta|v_P|^2/2\le\beta(1-q_P)$; its limiting mean is $3/4$ by the Maxwell covariance $I_3/2$. Weak convergence and the upper bound imply convergence of this second moment and uniform integrability of $\beta|v_P|^2$. The same holds for any fixed finite clover sum by Cauchy–Schwarz. The [equal-time conditional gluino hierarchy](signed_slice_gluino_hierarchy.md) applies at these fixed masses by the pressure theorem; the coincident canonical two-row norm bound controls its error against the tails of a clover product by the just-proved uniform integrability. Therefore the actual signed current pair at any fixed $R,m$ has the complete lattice Maxwell contraction times its flat massive Wilson gluino contraction in the $N\to\infty$ limit. This includes both original split endpoints and their adjoint links. At fixed offset the convergence is uniform over a compact mass interval by the subsequence argument, since the same proofs apply whenever $m_N$ converges and the infinite-lattice free propagator is continuous across zero mass.

**Separated continuum matrix.** For a spatial index $l\in\{1,2,3\}$ use cyclic order to denote the magnetic clovers by $B_1=F_{23}/g$, $B_2=F_{31}/g$, $B_3=F_{12}/g$, and their spin blades by $\Gamma_1=\gamma_2\gamma_3$, $\Gamma_2=\gamma_3\gamma_1$, $\Gamma_3=\gamma_1\gamma_2$. These components use the original ordered positive planes and their antisymmetry. The spectator has blade $\Gamma_3$ and barred blade $-\Gamma_3$. The supercurrent and mixing matrices for spatial direction $i$ and magnetic component $l$ are $-\Gamma_l\gamma_i$ and $\epsilon_{ijl}\gamma_j$ with the original oriented Euclidean spatial metric. In the coordinates scaled by $R$ write $r=|x|$ and $u=x/r$ in the simultaneous spatial slice. The one-color magnetic covariance with the spectator is

$$
 M_{l3}(x)=\frac{2u_lu_3-\delta_{l3}}{\pi^2r^4},\qquad
 \partial_i M_{i3}=0 .
$$

This follows by applying $(\partial_l\partial_3-\delta_{l3}\nabla_{\rm spatial}^2)$ to the four-dimensional massless Green function $1/(4\pi^2r^2)$ at equal time. For the massive contraction put

$$
 \Delta(r)=\int_0^\infty(4\pi t)^{-2}
                  e^{-\tau^2 t-r^2/(4t)}\,dt,
 \qquad G_\tau(x)=\tau\Delta(r)-\gamma_i u_i\Delta'(r).
$$

The derivative $\Delta'<0$ at every $r>0$, and $\Delta''+3\Delta'/r=\tau^2\Delta$. The lattice Wilson inverse at mass $\tau/R$ times $R^3$ and its first fine difference times $R^4$ converge to $G_\tau$ and its derivative, uniformly for $|\tau|\le1$ on fixed separated radial patches. For the low Fourier ball $|p|\le H/R$ change variables to $k=Rp$. The rescaled inverse is bounded by $C/|k|$ by the sine part of the Wilson symbol. Truncating near zero and then using uniform convergence on the compact annulus proves the low-mode assertion. On higher dyadic shells of radius $h\ge H/R$ the symbol derivatives of order $j$ cost $C_j h^{-1-j}$ uniformly. A difference multiplier supplies one additional factor of $h$. Integrating by parts $k_0>5$ times along the nonzero spatial separation bounds the scaled outer tail by $C H^{4-k_0}$. The same argument for the clover Maxwell multiplier, with derivative bounds $C_jh^{-j}$, gives its correlation and first derivative with scalings $R^4,R^5$ on increasing $k_0$. Fixed endpoint offsets are retained by their translation phases. In the limiting free products the backward divergence of the actual link midpoint in direction $i$ is exactly the half-sum of the centered difference of the gluino factor times the original covariance and the centered difference of the covariance times the original gluino factor, with the differences taken without a factor $1/2$ in this statement. It converges to the product derivative.

At $x=r e_3$ put $c=1/(\pi^2 r^4)$. Divide out the three adjoint colors and use the projection by trace divided by four. In continuum coordinates (the lattice columns have scalings $R^8,R^8,R^7$), the full two-by-three matrix there is

$$
 c\begin{pmatrix}
 \Delta''+2\Delta'/r & 2\Delta'/r & \tau\Delta \\
 -\tau\Delta' &0 &-\Delta'
 \end{pmatrix}.                                                    \tag{1}
$$

For the second row the trace of $\gamma_3\Gamma_l\gamma_i(-\Gamma_3)$ divided by four is $\delta_{li}$, since $\Gamma_l=\gamma_1\gamma_2\gamma_3\gamma_l$. The scalar part of $G_\tau$ therefore gives $-\tau\partial_i(M_{i3}\Delta)=-\tau c\Delta'$ for the supercurrent. The corresponding mixing trace vanishes. For the first row only the vector part of the gluino contraction contributes to each divergence. The mixing spin trace reduces its spatial derivative to

$$
 -\partial_3(M_{l3}\partial_l\Delta)
             +\partial_i(M_{33}\partial_i\Delta)=2c\Delta'/r.
$$

In the supercurrent the additional differentiated term is $\partial_i(M_{i3}\partial_3\Delta)=c\Delta''$. The mass insertion gives $\tau c\Delta$ and $-c\Delta'$. The [exact Clifford replay](verify_magnetic_ward_root.py) differentiates all spatial-plane and split-direction coefficients before evaluating on the specified ray.

The determinant of the last two columns in (1) is $-2c^2(\Delta')^2/r$, bounded away from zero at $r=1$ uniformly for $|\tau|\le1$. The second projected equation gives $Rb=\tau$ in the continuum scaling. The first then gives $z=1/2$ by the radial equation. At each fixed radius the original signed integrals and their mass-continuous normalized projections converge uniformly to their free lattice correlators as just proved. Choose increasing thresholds $N_j\ge j^2$ making every projected error for all radii $1\le R\le j$, all $|m R|\le1$ within the compact transfer interval, less than $j^{-10}$. An initial finite set of small radii can equivalently be omitted. Taking the inverse thresholds defines $L_N$. The rescaled matrices converge uniformly to (1) on each specified sequence, so the two fitted coefficients have the asserted limits. For all large $N$ the bare endpoint masses $m=\pm1/R$ give opposite signs of $b$ and its two-column determinant has no zero between them. Continuity of the original finite regulated integral gives the claimed real mass root and the bound on every such root.
