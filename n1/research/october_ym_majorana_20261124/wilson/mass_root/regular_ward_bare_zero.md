# First inverse-logarithmic coefficient of the unweighted temporal supercurrent row

On the thermal cubic $N^4$ torus use the two-sided separated point-split supercurrent and the spatial clover spectator at $2\le t<N/2$. Use the normalization of the [unweighted Ward matrix](separated_point_split_ward_mass.md). At **bare zero mass**, put $a=C_{\gamma S}(0^+,0)$. With the actual angular Pfaffian and regular covariant-curvature projector of the [regular Ward matrix](regular_ward_hierarchy.md), one has the convergent formula

$$
 \lim_{g\downarrow0}\log(1/g)[C_{\gamma S}(g,0)-a]
 =\frac{\int w(\theta)\,[P_0(\theta)C^{\rm reg}_{\gamma S}(\theta,0)-aP_0(\theta)]\,d^4\theta}
 {\pi^2 V P_0(I)\prod_{k\ne0\ {\rm periodic\ modes}}\lambda(k)^{-2}} .       \tag{1}
$$
This gives the first correction in the original signed integral for this row without a holonomy spectator. The nonvanishing in the [additional spatial-spectator test](regular_ward_hierarchy.md) is a separate consequence; (1) does not assign a sign to its angular integral.

Only the central core requires additional work beyond regular Gaussian integration. Use the spanning-tree section of the [center estimate](thermal_center_limit.md), central sign flips, the four imaginary toron vectors $v_i$, their maximum length $r$, and principal displacements $w_e=\exp(ig z_e\cdot\sigma/2)$. In $r\le\delta<1/8$ keep the torons fixed, without imposing a lower radial cutoff. Set $p=\max_{i<j}|v_i\times v_j|/g$. Keep exactly the linear array $F_0=dz+B$, where $B_{ij}(x)=-4(v_i\times v_j)1_{x_i=x_j=N-1}/g$ in the Pauli-angle convention. Then

$$
 \|F_0\|^2\ge c_N(|z|^2+p^2),\qquad S_W/g^2\ge c_N(|z|^2+p^2).
$$
The second bound follows from the physical chord comparison. For the first, the six double seam indicators are closed, and their harmonic means in their distinct planes are nonzero and independent. The tree-fixed curl on the remaining displacements is injective. The linear map from $z$ and the six seam coefficients to the full plaquette array thus has a positive least singular value on this fixed lattice.

The true exponent, the scaled clovers and the tree transports can now be replaced by their linear forms in the **difference** on the left of (1). After integration over displacements the absolute replacement error at fixed torons, divided by $g^{9V-9}$, is at most

$$
                      C_N(r+g)e^{-c_N p^2}.                        \tag{2}
$$
Indeed each seam commutator uses $(H_iH_j-H_jH_i)H_i^{-1}H_j^{-1}$: the first factor is exactly its quaternion cross product, the two inverse rotations differ from the center by $O(r)$. Expanding each of the four displacement factors in a plaquette costs at most $C g^2|z|^2$ at second order. The scaled curvature therefore differs from $F_0$ by at most $C_N(r+g)(1+|z|+p)^C$. On $g|z|$ sufficiently small, the identity $1-\cos\theta=\sin^2\theta/(1+\cos\theta)$ gives the same kind of bound for the exponent difference. For real nonnegative $u,v$, $|e^{-u}-e^{-v}|\le |u-v|(e^{-u}+e^{-v})$. The two preceding lower bounds absorb all polynomial losses. The complement where $g|z|$ exceeds the fixed threshold is exponentially small in $1/g^2$, including the tail in extending the Gaussian $z$ integral to infinity. The scaled Haar displacement Jacobians have error $C_Ng^2|z|^2$. The physical Pfaffian and its complete two-field minor are Lipschitz and bounded even when singular, so replacing them by their central values costs $C_N(r+g|z|)$ times the controlled curvature polynomial. This proves (2).

At fixed $B$ translate its exact part into $z$. Integration of the linear Gaussian produces the centered identity covariance on the exact curl space and deterministic constant curvature equal to the harmonic projection of $B$. The cross term with the exact part has mean zero. The trace against **any** double constant curvature insertion in the temporal supercurrent entry vanishes at bare zero: spatial fermion momentum is zero, the scalar Wilson numerator becomes $W(k,0)/D(k,0)=1/2$ for every antiperiodic time momentum, and its time transform and centered derivative vanish at the separated $t$. Electric-to-magnetic scalar traces are zero. Thus the remaining exact-curl covariance contributes exactly $a$ times the center vacuum integrand for every choice of the four torons, including the full $r$ of order $\sqrt g$ region. The subtracted linear numerator vanishes identically after displacement integration.

Integrating (2) over $r\le\delta$ costs at most $C_Ng^6(\delta+\sqrt g+g\log(1/g))$ by the four-holonomy radial estimate. After division by $g^{9V-3}$ this bounds all central-core error in the subtracted observable by $C_N\delta+o(1)$. On $r>\delta$ the regular-flat formula applies without change. The subtracted regular symbol is $O_N(|\theta-\theta_{\rm center}|)$ at each center. Nonzero modes vary smoothly; the potentially singular charged frequency has bounded projector, and its zero-spatial-momentum spin coefficient vanishes for the separated time test just established. The remaining fermion frequencies retain their thermal gap there. Thus the $|\theta-\theta_{\rm center}|^{-4}$ angular density is integrable after subtraction. Let $g\downarrow0$ and then $\delta\downarrow0$. The [absolute logarithmic normalization](absolute_center_response.md) of the physical signed vacuum completes (1).
