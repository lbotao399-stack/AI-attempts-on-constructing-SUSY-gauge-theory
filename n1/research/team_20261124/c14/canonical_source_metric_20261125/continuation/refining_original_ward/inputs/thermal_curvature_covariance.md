# Weak-coupling curvature covariance on a fixed cubic thermal gauge torus

Use the original pure Wilson law on a fixed four-torus of equal periods $N\ge3$, $V=N^4$. Use the tree section and the four actual toron coordinates of [the center-limit theorem](thermal_center_limit.md). If $U_P=u_0I+i v\cdot\sigma$ is a positively oriented fundamental plaquette in this section, its rescaled three-component curvature is $2v/g$. This agrees to leading order with the actual Pauli angle divided by $g$. On the real Hilbert space of color-valued plaquette arrays, with squared norm the sum of their ordinary Euclidean squares, let $d$ be the usual periodic curl from real one-forms to two-forms. Under the **original normalized** gauge integral the limiting curvature covariance is the orthogonal projector onto $\operatorname{im}d$ on the nonzero momenta, and one third times the identity on the 18 real constant color/plane coordinates. The mean is zero by global color invariance. In particular the harmonic sector contributes six units of trace.

## The logarithmically dominant coordinates

The sixteen central sign sheets give the same adjoint variables. Flip to the nearest positive-real-part quaternion in each toron and write $v_i$ for its imaginary vector ($i$ here labels the four lattice directions). Fix the unique maximizing length $r=|v_l|$ and its unit color direction $n$. Take $a_l=1$, $y_l=0$ and write the three other vectors as
$$
 v_i=r a_i n+(g/r)y_i,\qquad y_i\perp n .
$$
The constraint is $a_i^2+(g/r^2)^2|y_i|^2\le1$. Apart from fixed angular constants and the four smooth Haar factors $1/\sqrt{1-|v_i|^2}$, the Jacobian of the four torons is exactly
$$
            g^6\frac{dr}{r}\,dn\prod_{i\ne l}da_i\,d^2y_i .
$$
Write the $3V-3$ other free link displacements as $\exp(ig z_e\cdot\sigma/2)$, with zero $z_e$ on the tree and the four marked winding edges. Given $0<\epsilon<1/4$, restrict temporarily to $g^{1/2-\epsilon}\le r\le g^\epsilon$. On compact $y,z$ sets, $r$ and $g/r^2$ tend to zero uniformly, and the $a_i$ intervals tend to $[-1,1]$ away from their endpoints. The two-direction seam commutator has Pauli angle divided by $g$ tending to $-4n\times(a_i y_j-a_jy_i)$, since $[i v_i\cdot\sigma,i v_j\cdot\sigma]=-2i(v_i\times v_j)\cdot\sigma$. Terms with two transverse $y$ factors carry the extra $g/r^2$. Terms of higher order in $v$ in the commutator have an additional vanishing $r$: the exact commutator minus identity is $(H_iH_j-H_jH_i)H_i^{-1}H_j^{-1}$. All rotations multiplying $z$ tend to the identity in the adjoint. Thus the limiting full curvature array is
$$
 F=dz+B(y),\qquad
 B(y)_{ij}(x)=-4\,1_{\{x_i=x_j=N-1\}}
                        n\times(a_i y_j-a_jy_i),\quad i<j.       \tag{1}
$$
The limiting Wilson exponent is $\|F\|^2/2$, from $4(1-\tfrac12\operatorname{tr}U_P)/g^2$. The compact comparison (2) in the center theorem bounds this finite-$g$ exponent below by $c_V(\|z\|^2+\sum_{i\ne l}|y_i|^2)$ on these principal coordinates: the commutators with the largest toron alone contain $r^2|(g/r)y_i|^2$. It therefore supplies an integrable majorant also for any fixed curvature moments. Equivalently each product of rescaled curvature components is bounded by a constant times a power of $S_W/g^2$, absorbable in half the exponent. All $a$ domains are bounded and all extra Haar factors on this middle interval stay bounded.

The normalized omission of the two end intervals costs at most $C_V\epsilon+o(1)$ for each such integral, relative to $Z_{\rm gauge}$. Indeed the radial upper bound in the center proof is $C_Vg^{9V-3}dr/(r\sqrt{1-r^2})$ above $\sqrt g$, with $O_V(g^{9V-3})$ below it. Each omitted portion where the logarithm grows has length at most $\epsilon\log(1/g)$ in $dr/r$. For moments use half the exponent; this does not change the powers or logarithm. The central interval has logarithmic length $(1/2-2\epsilon)\log(1/g)$, and its rescaled integrands tend uniformly in $r$ on compact coordinate subsets to (1). Dominated integration, then $\epsilon\downarrow0$, gives the limiting joint normalized integrals with density $\exp[-\|dz+B(y)\|^2/2]$ in $z,y$, Lebesgue $da$ on the three coordinates of the face $a_l=1$, and uniform $dn$. The resulting weight after integration over $z,y$ is retained.

## Exact and harmonic plaquettes

The curl of the tree-fixed $z$ with zero distinguished cycles ranges bijectively over $\operatorname{im}d$. Indeed any closed one-form is a gradient plus a constant period; fixing its tree and four cycles removes both. Each plane-indicator in $B$ is closed since it depends only on its two active coordinates. Its constant harmonic component is its mean $N^{-2}$, and its remainder is an exact curl by the elementary periodic Fourier complex. Thus, at fixed $n,a$, the Gaussian of (1) has identity covariance on $\operatorname{im}d$ and independently identity covariance on its harmonic image, the six-dimensional space
$$
             n^\perp\otimes (a\wedge\mathbb R^4)
                 \ \subset\ \mathbb R^3\otimes\Lambda^2\mathbb R^4 .
$$
In fact a flat-Lebesgue Gaussian with density $\exp(-\|Lz\|^2/2)$ for any injective real matrix $L$ pushes forward to the standard Gaussian on its image. Here the exact part of $B$ can first be translated into $z$ without Jacobian. For the harmonic part $\sqrt V/N^2=1$, and the rotation $n\times$ preserves lengths on $n^\perp$. For one transverse component the three remaining $y_i$ have Gram matrix, up to the common factor 16, $|a|^2 I_3-a'a'^T$, where $a'$ omits $a_l=1$. Its determinant is $|a|^4$. The two transverse components consequently give normalized angular weight proportional to $|a|^{-4}da'$, independently of $n$. This is the solid-angle Jacobian of the map from the face $a_l=1$ onto its radial projection on $S^3$: the Gram determinant of its three tangent derivatives is $|a|^{-8}$. The four positive maximizing faces cover the sphere modulo the common sign, away from ties of measure zero. Thus $a/|a|$ has the uniform unoriented direction measure. The projector onto $a\wedge\mathbb R^4$ has average $I_6/2$ by sign flips and permutations of coordinates and its trace three. The independent color projection onto $n^\perp$ averages to $2I_3/3$. Their product gives exactly $I_{18}/3$ as claimed.
