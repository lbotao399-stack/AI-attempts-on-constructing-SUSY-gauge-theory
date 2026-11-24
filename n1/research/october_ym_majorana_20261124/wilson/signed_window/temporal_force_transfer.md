# Physical transfer of the temporal Wilson force and its contacts

Li Botao, human operator. OpenAI Codex. In the [actual Wilson Ward identity (6)–(10)](../../../stage30_20261124/wilson/ward/current_and_ward.md), $X_{e,i}$ inserts $T_i=-i\sigma_i/2$ on the left of the oriented link $e$. For a temporal link $h$ at site $x$ between two slices, change $h$ to $u h$ in the *gauge weight alone*, with $u=\exp(sT_i)$. Keep the original temporal spin boundary condition, all other links, and every fermion hopping term. The resulting ratio to the original gauge weight is
$$
 \exp\{-[S_W(U^{h\mapsto u h})-S_W(U)]/g^2\}.
$$
It depends on all six incident temporal plaquettes, with their original orientations. Let any spectator and original row polynomial be independent of that temporal link. The physical signed expectation of the shifted numerator is exactly the unshifted physical transfer with a local Fock rotation $\Gamma_x(u^{-1})$ on the earlier side of the marked bond. For the right shift $h\mapsto h u$ this rotation acts on the later side. Subscripts $i$ label the three actual color generators. Color-covariant components at a marked boundary are contracted before the physical trace is bounded.

**Haar substitution.** In the [canonical Wilson transfer](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) the temporal link transports the six canonical one-particle modes at $x$ by the adjoint representation on each of their two spin components. Its exact coherent overlap is the Fock representation $\Gamma_x(h)$ on the exterior algebra of these six modes. Taking $h'=u h$ in the full compact integral leaves the ordinary electric kernel with its original argument and replaces the fermionic transport by $\Gamma_x(u^{-1})\Gamma_x(h')$. All the original gauge projectors then integrate as before. The new factor acts trivially on spatial link coordinates and commutes with the electric convolution. For a right shift it is ordered on the other side of $\Gamma_x(h')$. A coherent temporal seam supplies the same fixed spin sign on both sides of the identity. Equivalently, this is Haar integration by parts for the temporal gauge projector, applied before taking any fermion determinant.

In the left-endpoint ordering, if $F[O]$ is the complete original same-slice insertion and $F$ the positive canonical slice Fock density, its normalized map becomes
$$
 \widehat O\, F^{1/2}\Gamma_x(u^{-1})F^{-1/2},
 \qquad \widehat O=F^{-1/2}F[O]F^{-1/2}.
$$
For the right endpoint it is $F^{-1/2}\Gamma_x(u^{-1})F^{1/2}\widehat O$. The scalar spatial Wilson multiplier commutes with the rotation. Independent vertex averaging applies to the combined color indices at that slice; this also accommodates a scalar test with externally fixed color direction. With all indices contracted the map preserves the physical space. Spectators on other slices use their ordinary physical maps. Coincident original Grassmann rows are mapped together inside $F[O]$.

**The generator bound.** Let $C_\kappa=4\sqrt{7+1/2592}$ on $|m|\le1/2592$. The [canonical half-density estimate (4)–(8)](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md) bounds each $F^{\pm1/2} c(v) F^{\mp1/2}$ or its creation analogue by $C_\kappa\|v\|$ for canonical rows. The infinitesimal generator at $x$ is the second quantization of $\operatorname{ad} T_i$ on two adjoint spin copies. Each copy has singular values $1,1,0$, since its rotation speed about the $i$-axis is one in this fundamental normalization. The second quantization is a sum of creation-annihilation products with coefficient sum four by the singular-value decomposition. Both normalized maps therefore satisfy
$$
 \|F^{\pm1/2}d\Gamma_x(T_i) F^{\mp1/2}\|\le4C_\kappa^2 .            \tag{1}
$$
The same bound applies to any unit color direction. The finite rotation costs at most $\exp(4|s|C_\kappa^2)$ by exponentiation. Differentiating at zero gives one insertion of $X_{e,i} S_W/g^2$ with cost $4C_\kappa^2$ on the corresponding boundary. The two minus signs in the derivative of the gauge and the compensated Fock weights cancel. For several derivatives of the shifted *whole weight* the exact contacts come from that differentiation; for example the second derivative contains $(X S_W/g^2)^2-X^2S_W/g^2$. Its Fock insertion is the square of the corresponding generator. Ordered shifts and distinct marked bonds likewise give ordered generator products; indices and physical source legs must form singlets at the marked boundaries or be averaged there. No moment of a single unbounded electric representation is required.

Take the original $E_0(x)$ of (7), the negative half-sum of the outgoing left temporal force and the incoming right temporal force. For one normalized spin output, $\gamma^0\lambda^i(x)$ is one unit original Majorana row in color $i$. Its complete same-slice source-map bound is $\sqrt{18145}/9$. Trace Hölder in the positive thermal transfer and (1) consequently give
$$
 \left|\left\langle g^{-2}\gamma^0 E_0^i(x)\lambda^i(x)
                      \prod_t O_t\right\rangle_m\right|
 \le 12 C_\kappa^2\frac{\sqrt{18145}}9\prod_t\|\widehat O_t\| .   \tag{2}
$$
The two occurrences of $i$ denote the adjoint color contraction in the supplied invariant metric. In (2) the spectators are gauge-invariant complete bounded slice sources at times distinct from $x_0$ and independent of the two marked temporal links. At coincident time use the complete row bound for the original polynomial including the additional gluino, retaining its prescribed contacts. The denominator is always the original invariant thermal trace. The estimate is uniform in all periods, the fine volume, coupling and the whole signed transfer mass interval, which contains the weak-coupling one-loop Ward mass. The factor $g^{-2}$ is the full gauge-weight stiffness.

If a spatial direction is used as transfer time, the original periodic spin closure introduces fermion parity in its trace. Its norm is one. The same proof for a force in that direction gives the right side of (2) times the [physical spin-seam ratio](static_spatial_transfer.md), with slice-source hypotheses now relative to that direction. Equation (2) is a cutoff bound on the indicated temporal component. Restoring the physically rescaled full divergence, all other forces, source derivatives and collision terms requires the remaining estimates in E07.

## The exact contact in the force variance

Assume every period is at least three, so the marked temporal link lies on six distinct temporal plaquettes. Write $F=X_{e,i}S_W/g^2$ for one fixed unit generator. Although the physical gauge marginal can be signed, its scalar characteristic function on $|t|<2$ obeys
$$
 0\le\langle e^{-it F}\rangle_m\le
 \frac{1+2\cosh y+2\cosh(2y)}5
 \left[\frac{Z(\beta')}{Z(\beta)}\right]^6,\qquad
 y=2\operatorname{arctanh}(t/2),\quad
 \beta'=\beta\sqrt{1-t^2/4}.                                      \tag{3}
$$
Here $Z$ is the normalized one-link Haar integral of the exponential Wilson factor, as in the [temporal plaquette transfer](temporal_plaquette_transfer.md).

Indeed write $q_P=\operatorname{tr}(U_P)/2$. On each of the six affected plaquettes the exact shift in the complex angle $z$ gives $q_P(z)=q_P(0)\cos(z/2)+2(X_{e,i}q_P)\sin(z/2)$. This uses the fundamental exponential and cyclicity also when the marked link occurs as an inverse. Since $F=-\beta\sum_{P\ {\rm incident}}X_{e,i}q_P$, replacing these six stiffnesses by $\beta'$ and shifting the one temporal link by $z=iy$ gives precisely the original gauge weight times $e^{-itF}$. The additive constants in the Wilson plaquette exponent are left at their original values. The Haar substitution identity holds for each fixed real $\beta'$ and every real shift, and extends to $z=iy$ by analyticity of these finite compact integrals. The compensation is exactly $\Gamma_x(\exp[-iyT_i])$ on one side of the changed slab.

The six changed temporal convolutions remain positive. Relative to the original electric kernel the product has norm bounded by $[Z(\beta')/Z(\beta)]^6$, from the nonnegative character eigenvalues with maximum ratio on the trivial representation. It commutes with the Fock rotation. The projection onto physical states averages the direction of the local charge rotation under vertex $SU(2)$; all other factors of the source-free trace commute with that joint gauge action. Each one-spin local exterior space of the three adjoint color modes has spins zero and one (its one- and two-particle sectors are both adjoints). The two-spin product therefore has local spins $J=0,1,2$. On spin $J$ the averaged rotation is the identity times $(2J+1)^{-1}\sum_{a=-J}^J e^{ay}$, the sum being over magnetic weights. The largest value is the spin-two value in (3). The averaged operator and the reduced electric kernel have a positive commuting product, bounded in quadratic-form order by that value times the one-link ratio to power six times the original kernel. Congruence with the physical half-slice weight and a trace against the other positive transfer powers prove (3).

At the origin $\beta'=\beta-\beta t^2/8+O_\beta(t^4)$, $y=t+O(t^3)$ and the spin-two factor is $1+t^2+O(t^4)$. Equality of both sides of (3) to one at zero gives
$$
 \langle F^2\rangle_m
 \ge \tfrac32\beta(\log Z)'(\beta)-2
 \ge \tfrac32\beta-\tfrac{17}{4}.                                  \tag{4}
$$
The last inequality uses $1-(\log Z)'(\beta)\le3/(2\beta)$. Equivalently the exact insertion $F^2-X_{e,i}^2 S_W/g^2$ is the squared local anti-Hermitian Fock generator. After the physical projection its mean lies in $[-2,0]$, since the three color directions have average minus the local Casimir divided by three. Discarding the Hessian contact would lose the growing term in (4). Both (3) and (4) hold at the signed perturbative mass choice on the true thermal transfer interval, uniformly in the box.

At fixed cubic volume the weak-coupling coefficient in (4) is sharp. In a rooted color frame the [actual limiting curvature law](../mass_root/thermal_curvature_covariance.md) has a standard Gaussian component on the image of the fine curl. At leading order $X_{e,i}S_W/g$ is its scalar product, up to sign, with the curl of the single unit link in color $i$. Its squared norm is six. To see that this remains true for an arbitrary edge, expand the six incident words at the central representative before projection: their signs form exactly the coboundary of that edge and adjoint central transports are identity. The Haar tree frames only rotate the single color direction. The harmonic curvature component is orthogonal to this exact curl. The bounded original thermal Pfaffian tends to its positive common central value in the logarithmically dominant shells. The same Gaussian limit therefore holds in the actual signed expectation. The energy comparison and the moment domination in that curvature proof permit the second moment as well as the bounded exponential test. Thus for each fixed real $u$,
$$
 \lim_{g\downarrow0}\langle e^{-iu F/\sqrt\beta}\rangle_m
       =e^{-3u^2/4},\qquad
 \lim_{g\downarrow0}\frac{\langle F^2\rangle_m}{\beta}=\frac32 .
$$
