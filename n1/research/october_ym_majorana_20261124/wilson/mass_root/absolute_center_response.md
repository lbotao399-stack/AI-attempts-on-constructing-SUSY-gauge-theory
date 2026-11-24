# Absolute first logarithmic correction for the original thermal sources

OpenAI Codex. Use $w(\theta),P_m(\theta),a_m$ and the center-sheet-averaged original source of the [regular-flat response](regular_flat_response.md). Write $V=\prod_\mu N_\mu$. Let $\lambda(k)=4\sum_\mu\sin^2(k_\mu/2)$ for the ordinary periodic momenta in (1) of that theorem. On the fixed thermal torus and $-1\le m\le1$,

$$
 \lim_{g\downarrow0}\log(1/g)
 \left[\frac{\int e^{-S_W/g^2}P_{m,2k}[f]\,dH}{Z_m}-a_m\right]
 =
 \frac{\int_{[-\pi,\pi)^4}w(\theta)
          [P_{m,2k}[f](\theta)-a_mP_m(\theta)]\,d^4\theta}
 {\displaystyle\pi^2 V P_m(I)
       \prod_{k\ne0\ {\rm periodic\ momenta}}\lambda(k)^{-2}}.       \tag{1}
$$

**Matching the logarithmic normalization.** Let $C$ be the common angular constant in the regular-flat unnormalized gauge integral divided by $g^{9V-3}$. Let $r$ be the maximum imaginary length of the four fundamental winding holonomies in the tree section. On $0<r<1/8$ let $J_g(r)$ denote the pure-gauge integral density relative to $g^{9V-3}dr/r$. There is a positive number $J$ such that

$$
 J_g(r)\longrightarrow J
 \qquad\hbox{whenever }r\longrightarrow0,\quad g/r^2\longrightarrow0 .
$$

Indeed use the [central toron coordinates](thermal_curvature_covariance.md), summing over the sixteen signs and the four choices of maximizing vector. The toron Jacobian after $dr/r$ supplies $g^6$ and the $3V-3$ principal tree displacements supply $g^{9V-9}$. Integrate the residual variables $a_i,y_i,z_e$ of that change of coordinates and the maximizing vector direction at each fixed $r$. On compact sets the rescaled plaquettes converge jointly as $(r,g/r^2)\to(0,0)$ to the fixed linear expression $dz+B(y)$ in (1) of that calculation. The same expression uses the actual two seams for rectangular periods. The Wilson comparison gives Gaussian domination in $y,z$ independently of both parameters. The three $a_i$ belong to $[-1,1]$ and their domain indicators converge almost everywhere. The Haar factors on the torons stay bounded uniformly for $r<1/8$, and the displacement principal Haar factors are bounded after scaling. Thus dominated convergence gives the joint limit $J$. Positivity follows by restricting $y,z$ to a bounded neighborhood of zero and $a_i$ away from the face boundary. No equality among the four periods enters this local argument.

The middle radial range $g^{1/2-\epsilon}\le r\le g^\epsilon$ has logarithmic length $(1/2-2\epsilon)\log(1/g)$ and its density tends uniformly to $J$. By the [global upper estimate](thermal_center_limit.md) the two omitted ranges cost at most $C_V\epsilon\log(1/g)+O_V(1)$ after the common $g^{9V-3}$ division. Consequently

$$
 \lim_{g\downarrow0}\frac{Z_{\rm gauge}}{g^{9V-3}\log(1/g)}=J/2 .
$$

To identify $J$ in the same angular normalization $C$, fix $\delta>0$ and use the annulus $\delta<r<2\delta$. Its boundaries have zero regular angular measure. Its divided pure-gauge integral tends to $C\int_{\delta<\max|\sin\theta_\mu|<2\delta}w(\theta)\,d^4\theta$. On the other hand the joint limit of $J_g(r)$ shows that this annular integral after division by $\log 2$ tends to $J$ when first $g\downarrow0$, then $\delta\downarrow0$. Indeed for any error tolerance choose $\delta$ small and then $g/\delta^2$ small to control the density throughout that annulus.

Near each of the sixteen central points translate to angular displacement $t$. The unique vanishing eigenvalue is $4\sum_\mu t_\mu^2/N_\mu^2+O(|t|^4)$. The product of other factors tends to $\prod_{k\ne0}\lambda(k)^{-2}$. On each Euclidean ray the annulus has limiting logarithmic radial width $\log2$, independently of the direction. For the unit three-sphere with surface measure $d\omega$, change variables in the four-dimensional Gaussian integral to obtain

$$
 \int_{S^3}\frac{d\omega}{(\sum_\mu\omega_\mu^2/N_\mu^2)^2}
  =2\pi^2 V .
$$

The sixteen centers cancel the factor $4^{-2}$ in the inverse square of the vanishing eigenvalue. Thus $J/(2C)=\pi^2 V\prod_{k\ne0}\lambda(k)^{-2}$. The signed partition divided by $Z_{\rm gauge}$ tends to $P_m(I)$ by the center theorem. Combining this with the absolutely convergent regular-flat numerator proves (1). In particular for $f=3-\operatorname{tr}_{\rm adj}H_1$ its positive first logarithmic coefficient follows by using $P_m(\theta)4\sin^2\theta_1$ in the angular numerator.
