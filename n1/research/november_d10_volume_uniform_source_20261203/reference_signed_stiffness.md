# A common scalar subtraction at positive and negative bare masses of physical size

Consider the original SU(2) Wilson action with one adjoint Wilson–Majorana fermion, normalized Haar links, periodic space and AP fermion time. Fix lattice length units, a mass floor $\mu>0$, and the **same** two bare parameters at every physical period at spacing $a$:
$$
 \beta(a)=a^{-40},\qquad \mu a\le |m_a|\le 1/2592.
$$
Either sign is allowed, including $m_a=-\mu a$. Periods $P=(P_0,\ldots,P_3)$ are first fixed with $N_i=P_i/a$ integers. Put $P_{\min}=\min_i P_i$. For the signed scalar slope $\sigma_{a,P}=V^{-1}\partial_m\log Z$ and the equal-slice hole coefficient $\kappa_{a,P}=c_{a,P}/(1+m_a)^2$, use the common subtractions
$$
 \sigma_\infty(m)=6 I s_m, \qquad
 \kappa_\infty(m)=6 I(\omega_m s_m)/(1+m)^2 ,
$$
where $I$ is normalized integration over the infinite-lattice Brillouin zone, and $s_m,\omega_m$ are the explicit scalar symbols in the [flat calculation, equations (1)–(3)](reference_flat.md). We prove
$$
\begin{split}
 |\sigma_{a,P}-\sigma_\infty(m_a)|&\le C N_{\min}^{-6}|m_a|^{-3}+O_{P,\mu}(a^5),\\
 |\kappa_{a,P}-\kappa_\infty(m_a)|&\le C N_{\min}^{-6}|m_a|^{-1}+O_{P,\mu}(a^5).
\end{split} \tag{1}
$$
The constant in the Fourier terms is universal for the stated cap. Consequently
$$
 \limsup_{a\downarrow0}a^{-3}|\sigma_{a,P}-\sigma_\infty(m_a)|
 \le C\mu^{-3}P_{\min}^{-6},\qquad
 \lim_{a\downarrow0}a^{-2}|\kappa_{a,P}-\kappa_\infty(m_a)|=0.       \tag{2}
$$
For a fixed reference period $P_*$ and a larger period with a common spacing grid, the first rescaled difference is bounded by $C\mu^{-3}(P_{\min}^{-6}+P_{*,\min}^{-6})$ in the inner limsup. The second tends to zero there. The finite bound survives sending the physical periods to infinity **after** the cutoff limit. Direct use of the common Brillouin-zone subtractions also works for incommensurate physical periods with their respective admissible grids. The proof does not give a finite-$a$ error uniform over arbitrarily large aspect ratios or volumes.

## The signed observables as original source coefficients

Write $x=1+m$, $V=\prod_i N_i$, $w(D)=\operatorname{Pf}(CD)/\operatorname{Pf}(C)$ and $Z=\int w(D)\,dg_W>0$, where $dg_W=e^{-\beta \mathcal S}dU$ is the unnormalized Wilson gauge measure. Spatially and temporally homogeneous additive scalar sources are special cases of the exact time-local spatial-kernel source map. On the original twelve-component spacetime spin-color space let
$$
 H_1=I,\qquad H_2(U)=x^{-1}I-\widetilde B(U)^{-1}.
$$
Here $\widetilde B$ acts slice by slice as $x+W_s$, and is lifted as the identity on the four spin components. In the coherent spin pair the relative first variation of the complementary Fock multiplier for a fixed scalar kernel $H$ is $\mathrm d\Gamma((B^{-1/2}H B^{-1/2})^T)$. Thus for $H=xI-x^2 B^{-1}$ it equals exactly $\mathrm d\Gamma((xB^{-1}-x^2B^{-2})^T)$, whose homogeneous one-slice expectation is $V_s c$ by the definition of the hole excess. Summing time slices gives $Vc$. This identifies both normalized scalar coefficients by **undivided**, source-linear original Pfaffian derivatives:
$$
 \sigma_{a,P}\text{ or }\kappa_{a,P}=
 \frac{1}{V Z}\int \left.\frac{d}{dz}w(D+zH_j)\right|_{z=0}dg_W .
                                                               \tag{3}
$$
The derivative holds $H_j(U)$ fixed. Each kernel is gauge covariant, real symmetric and spin scalar on its slice. At singular gauge fields the polynomial on the right remains defined. At invertible fields the integrand divided by $V$ equals $w(D)f_j(U)$ with $f_j=(2V)^{-1}\operatorname{Tr}(D^{-1}H_j)$. This identification for $H_2$ concerns the equal-slice part alone. [Original scalar-kernel action and Fock variation (2), (4)](../team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md) · [Thermal definition of the excess (1)–(4)](scalar_excess.md)

## Uniform approximation by commuting holonomies on the good event

Put $\eta=a^{16}$ and define $G$ by $\|I-U_p\|\le\eta$ on **every fundamental plaquette**. Set $M=\max_i N_i$. On $G$, a periodic gauge transformation and commuting fundamental holonomies give a flat torus link field $U_0$ such that
$$
 \max_e \|U_e-(U_0)_e\|\le C\big[M^2\eta+M\sqrt\eta\big]             \tag{4}
$$
in that gauge for sufficiently small $M^2\eta$. Here and throughout, constants independent of the lattice size precede explicit powers of $M$.

To prove this, choose at each vertex the based path following the four coordinate directions in increasing order inside a fundamental rectangle. Gauge-transform by these path transports. Interchanging two neighboring steps in different directions changes a transporter by at most one plaquette chord by unitary invariance and the triangle inequality. For a link in direction $j$ away from its seam, move its final step past the later-coordinate tail, costing at most $4M\eta$. At its seam, the same move creates a full $j$ cycle. Commuting the cycle to the base past the earlier-coordinate prefix costs at most $4M^2$ elementary interchanges. Thus the resulting seam link is within $C M^2\eta$ of the fixed based cycle holonomy $U_j$. The rectangular sweep comparing two cycle orders gives $\|U_i U_j-U_j U_i\|\le N_i N_j\eta$. These operations are comparisons of paths on the original periodic gauge lattice. The scalar AP sign on the temporal fermion seam is kept on both systems.

For the rounding of the four cycles write $U_i=b_i I+i v_i\cdot\tau$, with Pauli matrices $\tau$, $b_i^2+|v_i|^2=1$. The commutator norm equals $2|v_i\times v_j|$. Put $\epsilon=M^2\eta$ and $L=\max_i |v_i|$. If $L\le \sqrt\epsilon$, replace each $U_i$ by its nearest center sign. The chord cost is at most $2\sqrt\epsilon$ for sufficiently small $\epsilon$. Otherwise keep the axis of a vector realizing $L$. The perpendicular part of each other vector has length at most $\epsilon/(2L)\le\sqrt\epsilon/2$. Project to the two real coordinates formed by $b_i$ and the axial component of $v_i$, then normalize that pair to length one. The change is at most twice the removed perpendicular length. The resulting cycles commute and, inserted on their respective seams with identity links elsewhere, define the required flat field. This proves (4) without assuming a sector or trivial holonomy.

In the adjoint representation the chord increases by at most a fixed factor, by conjugation and unitarity. Every covariant shift is a permutation followed by a block-diagonal link matrix. The operator norm of the shift difference is bounded by the maximum adjoint chord independently of the lattice size. The Wilson projectors and number of directions are fixed. Thus $\|D-D_0\|+\|\widetilde B-\widetilde B_0\|\le C(M^2\eta+M\sqrt\eta)=O_P(a^7)$ at fixed $P$. Since $B,B_0\ge xI$, the resolvent identity gives the same $O_P(a^7)$ cost for the difference of $H_2$.

For every commuting twist the squared flat Dirac symbol is
$$
 m^2+2(1+m)\sum_{\nu}(1-\cos p_\nu)
     +2\sum_{\nu<\rho}(1-\cos p_\nu)(1-\cos p_\rho)\ge m^2.
$$
It follows that $\|D_0^{-1}\|\le |m|^{-1}$ and $\|D^{-1}\|\le2|m|^{-1}$ on $G$ for all sufficiently small $a$ at each fixed $P$. The straight short group geodesics between corresponding links stay within the bound (4) of the flat links. Their Dirac matrices therefore remain invertible. The flat twists can themselves be contracted within the common maximal torus without closing the gap at this mass. At identity links the AP frequencies make the matrix invertible through $m=0$ on the interval from the stated mass to positive mass. This follows since a zero would require every sine to vanish and the Wilson sum to equal $-m$; the only small possible integer value of that sum is zero, which would require temporal momentum zero. Hence the oriented Pfaffian on $G$ has the positive sign inherited from positive mass, including when $m<0$. We make no pointwise sign choice on $G^c$.

The two-inverse identity $D^{-1}-D_0^{-1}=D^{-1}(D_0-D)D_0^{-1}$ and $|\operatorname{Tr}X|/(2V)\le6\|X\|$ bound $|f_j(U)-f_j(U_0)|$ by $C_{P,\mu}a^5$ for both marks. Even if an arbitrary choice of rounded toron varies discontinuously, every allowed toron satisfies the same two bounds in [the twist-uniform quadrature proof](reference_flat.md). We use only their common numerical envelopes about the bulk coefficients. This compares every good integrand with the *same* subtraction.

## The exceptional event and the original signed divisor

All complementary degrees used in (3) exist on $G^c$. Here a rough global estimate is adequate. The mass cap and $x>0$ give common constants $\|D\|\le9$, $\|H_j\|\le 3$. For complex $|z|=1$, the Pfaffian determinant identity gives $|w(D+zH_j)|\le12^{6V}$, hence the same bound on its first derivative at zero by the Cauchy estimate. Also $|w(D)|\le9^{6V}$. The previously proved physical vacuum compression yields $Z\ge(37/10)^{6V}Z_g$ for this cap, with $Z_g=\int dg_W$. This lower bound uses the original signed AP transfer and the same pure gauge weight. [Signed pressure comparison](signed_pressure.md)

With $\mathcal S=\sum_p(1-\operatorname{tr}U_p/2)$, the fundamental SU(2) chord squared is twice the plaquette action. Thus $G^c$ implies $\mathcal S\ge\eta^2/2$. For $\beta\ge1$ the pure-gauge partition satisfies $Z_g\ge\exp[-C V(1+\log\beta)]$. Indeed, restrict each of the $4V$ links to a ball of radius $c/\sqrt\beta$ at the identity. Its normalized Haar mass is at least $c'\beta^{-3/2}$ by the three-dimensional SU(2) angle formula. All $6V$ plaquette chords on this product are at most $4c/\sqrt\beta$. In particular $\beta\mathcal S\le C V$ there. The product restriction supplies only this normalization lower bound; all configurations are present in (3). Therefore for $j=1,2$
$$
 \frac{1}{Z}\int_{G^c}\left(|w(D)|+
       V^{-1}|\partial_z w(D+zH_j)|_{z=0}\right)dg_W
 \le 2\exp[C V(1+\log\beta)-\beta\eta^2/2].                          \tag{5}
$$
The notation inside the integral denotes the modulus of the derivative evaluated at zero. Since $V=a^{-4}\prod P_i$ and $\beta\eta^2=a^{-8}$, this is smaller than every power of $a$ at each fixed physical period. In particular it pays for both the normalized exceptional mark and the exceptional vacuum times any $O(a^{-1})$ bulk reading.

Finally $0\le Z^{-1}\int_G w(D)dg_W\le1+Z^{-1}\int_{G^c}|w(D)|dg_W$. Split the exact signed expression (3) into these two events. On the good event take the error from the common flat bulk value and use the positive good weight. On the bad event apply (5) to the marked numerator minus that same bulk value times the vacuum. This proves (1)–(2), including signed cancellation and the true divisor on negative masses.

The result provides common numerical subtractions for these two scalar channels at finite positive stiffness along the displayed very weak gauge-coupling trajectory. It preserves all original histories and all thermal and gauge boundary conditions. It gives no control for logarithmic running of the bare coupling, for masses parametrically smaller than $a$, or for the remaining centered cyclic scalar covariance. In particular it does not locate a propagating Ward mass or establish the full D10 hierarchy.
