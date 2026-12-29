# The extended BV equation of the actual compact integral

We construct a master **defect** with gauge, four commuting supersymmetry and four odd translation ghosts. Its first row is the microscopic Ward insertion. Its second row fixes a common equation-of-motion subtraction for **all ten** symmetric spinor pairs and displays exactly what remains. A separate [physical complex](physical.md) has zero curvature under the hypotheses on the reconstructed charges. These two statements have different domains.

## 1. Conventions, density and gauge sector

Use the pure massless [measure](regulator.md), originally [here](../measure_and_chiral.md), with positive exponent and all four spin cuts. The formula for the current uses [Ward (1), (11)–(17)](../ward20_current_and_defect.md) with every spinor antiperiodically extended on each cut. This extends the older temporal-only identity by the same nearest-hop sign cancellation. For any compact $G$ use the orthogonal projection to $dL(\mathfrak g)$ of $\frac18\sum_{\rm clover}(L(U_p)-L(U_p)^\dagger)$, in the metric of the regulator. This is precisely the old clover for $SU(2)$. Write $D=D_{\rm ad}$, $\rho=W(U)e^{\lambda^TCD\lambda/2}$ and $\mu$ for the product Haar and increasing-order Berezin reference measure.

Adjoin the following **formal** variables. In a monomial they carry their listed super parity, independently of ghost number.

| variable | parity | ghost number | purpose |
|---|---:|---:|---|
| $c_x^a$ | odd | 1 | site gauge algebra |
| $z^\alpha$, $\alpha=1,\ldots,4$ | even | 1 | rigid SUSY, both Weyl components |
| $\tau^\mu$ | odd | 1 | translations |
| $q^*_i$ for each field or ghost $q^i$ | $1-p_i$ | $-1-\operatorname{gh}q^i$ | conjugate source |

Here $p_i$ is the parity of $q^i$. All these sources are external. No ghost integral, orbit denominator or gauge-fixing determinant enters the physical normalized expectation. Use polynomial functions completed in positive ghost order when expanding exponentials. The canonical equations can be written in local link coordinates, with antifields transforming as covectors. With all derivatives left, set
$$
 \Delta f=\mu^{-1}\sum_i(-1)^{p_i}\partial_i(\mu\,\partial_{q_i^*}f),\qquad
 (f,h)=(-1)^{|f|}\{\Delta(fh)-(\Delta f)h-(-1)^{|f|}f\Delta h\}.               \tag{1}
$$
The reference density includes a constant formal ghost volume. The link Jacobian in $\mu$ is strictly positive in an honest chart. The physical weight $\rho$ never enters $\mu^{-1}$. This is divergence on multivectors, hence coordinate independent. In link frames the corresponding Lie bracket term must be included. In coordinates $\Delta^2=0$ by conjugating the flat operator by $\mu$. This convention gives the two plus signs of the [mixed-link calculation (1)](../mixed_ghost_gauge_antifield_contacts.md). We work at $\hbar=1$.

For an odd field $s$, set $H_1=\sum(-1)^{p_i}q_i^*s q^i$. Direct expansion of (1) yields
$$
 (H_1,f(q))=s f,\quad \Delta H_1=\operatorname{div}_\mu s,\qquad
 \tfrac12(H_1,H_1)=-\sum_i q_i^*s^2 q^i .                                    \tag{2}
$$
For the last equality both sides have degree one in antifields. Their bracket with each $q^i$ agrees by Jacobi and $(F,q^i)=-\partial_{q_i^*}F$ for odd $F$. This fixes the signs also for odd fields.

Take $s_g U_{xy}=c_xU_{xy}-U_{xy}c_y$, $s_g\lambda_x=[c_x,\lambda_x]$ in the graded sense, $s_g c_x=\frac12[c_x,c_x]=c_x^2$. Rigid ghosts are gauge singlets. The **plus** sign follows, for example, by applying $s_g$ to a column with $s_g f=c f$. Then $s_g^2 f=(s_g c-c^2)f$. Both link endpoints obey the same identity and $s_g^2c=0$. The gauge fields act on functions by the infinitesimal pullback of a left action. Their even fundamental vector fields have the opposite Lie bracket. Left and right Haar derivatives have zero divergence. Both the adjoint trace and the ghost trace vanish by unimodularity, and $s_g\rho=0$ by gauge covariance. Thus
$$
                              \Delta(\rho e^{H_g})=0                            \tag{3}
$$
globally for $H_g$ the lift of $s_g$. The same proof covers the entire SQCD density, with $s_g\phi=c_W\phi$, the conjugate column and all auxiliary and matter spinors in their actual representations. Only the infinitesimal gauge action is resolved by $c$. For disconnected groups impose invariance under the component group as well.

On the positive collar the antifield-number lowering classical term $(\log\rho,-)$ sends a field antifield to its Euler derivative up to the sign in (1). The $c^*$ term of the lift gives the Noether identity. Explicitly the leading constraint from $c_a^*$ is the infinitesimal orbit vector contracted with the field antifields, and its next lowering is $G_a\log\rho=0$. The global weighted form is $G_a\rho=0$. Keeping the ghost antifields is essential to this identity. This is the start of the Koszul–Tate complex. We do not assume it is a resolution at singular orbits. For fermion fibers a precise replacement is given [here](sources.md).

## 2. One rigid source with the correct seam

There is no nonzero covariantly constant spinor in the chosen spin structure even at trivial color links. Take **four constants** $z$ on a fundamental box and extend them as $z_x$ with the spin signs on its cover. Thus $z_x z_x^T=zz^T$ everywhere but a difference across the cut need not vanish. This is a prescribed section for the charged test. It is not an assertion of translation invariance. Define
$$
 h_x=\Gamma z_x,\quad v_\nu=z^TC\gamma_\nu z,\quad
 \ell_{x\mu}= (z_x^TC\gamma_\mu\lambda_x^a)T_a,\quad
 \gamma(F^a)=\tfrac12\sum_{\rho,\sigma}\gamma^{\rho\sigma}F^a_{\rho\sigma}.
$$
For $y=x+\hat\mu$ let $Q_z$ be precisely the odd variation
$$
 Q_z U_{xy}=\tfrac g2(\ell_{x\mu}U_{xy}+U_{xy}\ell_{y\mu}),\qquad
 Q_z\lambda_x^a=\tfrac2g\gamma(F_x^a)z_x .                                    \tag{4}
$$
Choose the following covariant representative of translations in lattice units:
$$
 P_\nu U_{xy}=\tfrac12(F_{\nu\mu}(x)U_{xy}+U_{xy}F_{\nu\mu}(y)),\qquad
 P_\nu\lambda=\nabla^c_\nu\lambda,\qquad \nabla^c_\nu=(T_\nu-T_\nu^\dagger)/2 .
                                                                            \tag{5}
$$
Both are derivations, extended by zero on ghosts. (5) is a field variation. It is not a logarithm of the discrete translation group. Its commutators are retained. In the continuum it represents a translation modulo gauge, with $\nabla_\nu$ on adjoint fields and $F_{\nu\mu}$ on the connection. Put
$$
 s=s_g+Q_z+\tau^\nu P_\nu+2v_\nu\partial^L_{\tau^\nu},\qquad s z=0.             \tag{6}
$$
There is no extra $A_\mu$ term in $sc$ in this covariant representative. On gauge-invariant continuum words one still has to take the projected translation bracket. The covariant commutators in (9) below include gauge rotations.

The two endpoints in (4) are separately divergence-free, and $\lambda$ is shifted independently of itself. This proves $\operatorname{div}Q_z=0$. One can retain $\operatorname{div}_\mu(\rho P_\nu)$ in all formulas without a logarithm. In fact $\operatorname{div}_\mu P_\nu=0$ for (5). The trace of $\nabla^c$ vanishes. For a clover leaf based at a link endpoint the $a$-component is $-\operatorname{Re}\operatorname{tr}_L(T_a U_p)/2$. A differentiated occurrence of the same link, either first or last in the leaf, contributes a signed trace with $\sum_a T_a^2$ inserted. This matrix commutes with every $L(g)$ by invariance of the metric. The two $\mu$ edges of the same plaquette have opposite signs, and each occurs at both endpoints with the same prefactor. All terms cancel on summation. This uses periodic links, also at side two where distinct links have the same two sites.

## 3. The quadratic antifield is fixed by the full spin symbol

Set
$$
 H_2=2\sum_{x,a}\big((\lambda_x^a)^*{}^T h_x\big)^2,\qquad
 M_z=4h_xh_x^T,\qquad H=H_1+H_2 .                                             \tag{7}
$$
The antifields of $\lambda$ are even. $M_z$ is the Hessian of $H_2$ at each site and color. For each commuting four-spinor $z$ the donor Clifford matrices satisfy
$$
 z^TC\gamma_\mu\Gamma z=0,\quad
 z^TC\gamma_\mu\gamma(F)z=-v_\nu F_{\nu\mu},\qquad
 2\sum_\nu\gamma^{\mu\nu}zz^TC\gamma_\nu+2v_\mu I
                       =-2(\Gamma z)(\Gamma z)^TC\gamma_\mu .                 \tag{8}
$$
The first identity is skew transpose. The three-gamma part of the second is skew after multiplication by $C$. For a direct finite proof of the third, expand in $z_i z_j$ for $i\le j$. With $E_{ij}=e_i e_j^T$ and $B_{ij}=(E_{ij}+E_{ji})/(1+\delta_{ij})$ the coefficient is
$2\sum_\nu\gamma^{\mu\nu}B_{ij}C\gamma_\nu+
 2\operatorname{tr}(C\gamma_\mu B_{ij})I+2\Gamma B_{ij}\Gamma^TC\gamma_\mu$.
Substitution gives the zero matrix for all forty pairs of indices and directions. [The exact replay](check_bv.py) uses these literal matrices over the Gaussian rationals. Since the free first derivative of $D$ is $\gamma_\mu/2$ in position units, any constant sitewise equation Hessian canceling that first jet must be $M_z$ by right multiplication with $\gamma_\mu^{-1}C^{-1}$. This uniqueness is only for this first jet and ansatz.

Independently, add a normalized real adjoint auxiliary $B$, exponent $-B^2/2$, with increments $Q_z\lambda\mapsto Q_z\lambda+2h_x B$, $Q_z B=2 h_x^T C(D\lambda)_x$ in each color. These two increments cancel in the exponent variation. At $B^*=0$, Gaussian pushforward of $-2\lambda^{*T}h B$ gives exactly (7). This calculation fixes its sign and factor. It does not assume that the enlarged lattice transformations close off shell.

All gauge directions commute with (4)–(5) as equivariant fields. Hence $s^2$ vanishes on the ghosts and on original fields is
$$
 s^2=Q_z^2+2v_\nu P_\nu+\tau^\nu[P_\nu,Q_z]
                           +\tfrac12\tau^\mu\tau^\nu[P_\mu,P_\nu] .             \tag{9}
$$
Moreover $\Delta H_2=(H_2,H_2)=(H_1,H_2)=0$. For the last identity the gauge color matrices and the signed central shifts are skew on site-color space and commute with the site-constant $M_z$. The $\lambda$ shift in (4) is independent of $\lambda$. The derivative of the link tangent along the column $h_x$ vanishes by (8). No $z^*$ is present. This proves cancellation of the possible quadratic-antifield part of the defect even across the sign cuts.

## 4. The entire weighted master defect

**Theorem.** With the choices (1)–(7), on the full compact field domain including the zero collar,
$$
 \begin{aligned}
 \mathscr M_\rho&=e^{-H}\Delta(\rho e^H)\\
  &= Q_z\rho+\tau^\nu\operatorname{div}_\mu(\rho P_\nu)
       -\sum_i q_i^*\,\rho\,s^2q^i
       -\sum_{x,a}(\lambda_x^a)^*{}^T M_z\,\partial^L_{\lambda_x^a}\rho,
                                                                            \tag{10}\\
                      &\Delta(e^H\mathscr M_\rho)=0 .
 \end{aligned}
$$
Indeed the product rule gives $(H,\rho)+\rho(\Delta H+\tfrac12(H,H))$. The sign of the final term uses the odd field coordinate in (1). Equations (2)–(3) and the vanishing terms just proved give (10). The second line of the theorem is $\Delta^2=0$, valid without dividing by $\rho$. In particular there are **no omitted higher-antifield coefficients of (10)**. Exponentiation still generates arbitrarily many marked insertions.

On the support interior one can use $S=\log\rho+H$,
$\mathcal M=\tfrac12(S,S)+\Delta S$,
$\mathcal D=(S,-)+\Delta$.
Then $\rho\mathcal M=\mathscr M_\rho$, $\mathcal D^2=(\mathcal M,-)$ and $\mathcal D\mathcal M=0$. These follow from (1) and Jacobi. A global version acting on weighted multivectors is
$$
 \widehat{\mathcal D}A=e^{-H}\Delta(e^H A)
 =\Delta A+(H,A)+\left(\Delta H+\tfrac12(H,H)\right)A .
$$
It squares to zero, with $\widehat{\mathcal D}\rho=\mathscr M_\rho$. Its last multiplication term makes it a differential of a module, not an unbroken symmetry of the weight. For example consistency relates the Euler derivatives of the first row to divergences of the bracket rows. It does not force either set to vanish.

### Linear source and scalar row

With the microscopic $S_\mu,B$ of [Ward (1), (15)–(17)](../ward20_current_and_defect.md), the SUSY coefficient is exactly
$$
 Q_z\rho=-g^{-1}\sum_x z_x^TC\,\big[\rho(\partial^c_\mu S_\mu+B)(x)\big].
                                                                            \tag{11}
$$
The bracketed product is defined by differentiating $W$ and $D$ before any division. In particular the quadratic exponent gives
$(Q_z\lambda)^TCD\lambda+\frac12\sum_e v_e^a\lambda^TC(X_{e,a}D)\lambda$
with $v_e^a T_a=(Q_z U_e)U_e^{-1}$. The cubic piece contains the derivative of the polar sign at noncommuting $H,\delta H$ from Ward (16). This fixes the action sign. Substituting arbitrary spin profiles into (4) gives (11) component by component. For the full source variation the integral of $Q_z(\rho O)$ vanishes, so
$$
 \sum_x z_x^TC \int\mu\, [\rho(\partial^c S+B)(x)]O
                      =g\int\mu\,\rho Q_z O .
$$
Antiperiodicity allows arbitrary values on the fundamental box, including boundary sites. On using a **nonconstant** test profile the lift still exists but the cancellations in (7)–(10) must be recomputed for that profile, in particular the commutator of the translation stencil with $M_x$. Extracting (11) needs no assertion about those higher coefficients.

### All spin pairs at $\tau=0$

The field coefficients of (10) after the overall minus sign are $\rho$ times the following vector $R$:
$$
 \begin{aligned}
 R U_{xy}&=\tfrac{g^2}{4}
             \big(U_{xy}\ell_{y\mu}^2-\ell_{x\mu}^2 U_{xy}\big),\\
 R\lambda_x^a
   &=\tfrac2g\gamma(Q_zF_x^a)z_x
       +2v_\nu\nabla^c_\nu\lambda_x^a
       +4h_x h_x^TC(D\lambda)^a_x .                                           \tag{12}
 \end{aligned}
$$
Here $Q_zF$ replaces each link in each of the four clover loops by (4), with $Q_z U^{-1}=-U^{-1}(Q_zU)U^{-1}$. For the first line apply the odd product rule to (4). The two terms $\ell_x U\ell_y$ cancel. The terms from $Q_z\ell$ equal $-2vP U$ by (8), including the far endpoint. $\ell^2$ is half the graded bracket and lies in the Lie algebra with even nilpotent coefficients. The gluino equation uses $\partial_\lambda^L\rho=\rho CD\lambda$. Thus a *common*, integrable subtraction is fixed with the correct ordered contact.

For $z=\xi+\eta$ of opposite chiralities take only bidegree $(1,1)$. Then $v_\nu$ contributes $2\xi^TC\gamma_\nu\eta$, and $M_z C$ contributes $-2\gamma(\xi^TC\gamma\eta)$ by (8) or direct substitution. The second line of (12) is the previously measured
$\{Q_\xi,Q_\eta\}\lambda+4(\xi^TC\gamma_\nu\eta)\nabla^c_\nu\lambda-2\gamma(\xi^TC\gamma\eta)D\lambda$.
The [skew contact obstruction](../mixed_ghost_quadratic_antifield.md) for a further subtraction still applies. The $[\gamma(v),\gamma(p)]$ piece of a bare same-chirality contact cannot be set to zero by declaring (7) a solution of the full QME.

In fact the first line of (12) already prevents an exact microscopic master equation with this ansatz for any nonabelian factor. Choose a nonzero spinor for which $z^TC\gamma_\mu$ has a nonzero component, two noncommuting colors at a single site, and an outgoing link with distinct endpoints. The coefficient of the two corresponding gluinos in $\ell_x^2$ is the square of that component times the nonzero commutator. At identity links the empty scalar body of $\rho$ is positive. No term in (7) supplies a link-antifield correction to this coefficient. This is an obstruction for the specified choice of lift, not a no-go theorem for every BV action.

### Smooth comparison and its cost

For fixed smooth periodic connections and smooth spin sections sampled in a box, with $U$ equal to parallel transport, use dimensionless $\lambda$ of bounded $C^2$ norm, fixed $g,z$, and spacing $a$. On jets away from the cuts,
$$
 Q_zF_{\rho\sigma}=ag\big[z^TC\gamma_\sigma\nabla_\rho\lambda
                             -z^TC\gamma_\rho\nabla_\sigma\lambda\big]+O(a^2).
$$
Indeed at one corner compare the two occurrences of the $\sigma$ tangent in the oriented loop by transport in the $\rho$ direction. Their signed difference is $a$ times the covariant derivative, with the endpoint average changing this by $O(a^2)$. The two $\rho$ tangents give the negative exchange. Moving the base corner changes a transported difference by $O(a^2)$, and replacing the loop by identity in this calculation costs $O(a^2)$. The anti-Hermitian projection and four leaves give the stated factor. Also
$$
                    D\lambda=\tfrac a2\gamma_\mu\nabla_\mu\lambda+O(a^2).
$$
For the latter, $B=-1+a\slashed\nabla+O(a^2)$ on smooth samples and $H^2=B^\dagger B=1+O(a^2)$ there by a finite-stencil expansion. On the gapped support the function
$f(t)=(t^{-1/2}-1)/(t-1)$ with removable value at one is bounded and analytic on an open neighborhood of $[1/2,169]$. In particular $f(H^2)$ is bounded in counting $L^2$. It is also uniformly bounded in the row-sum norm for fixed spin and color. Expand around the interval midpoint, choosing a radius strictly between half the interval length and the midpoint. The degree-$j$ term has exponentially small operator norm and range $2j$, hence row sum at most $C(1+j)^2$ times that norm by Cauchy–Schwarz. Apply $B f(H^2)$ to $(H^2-1)\lambda$. This proves the pointwise comparison uniformly even on varying tori with fixed smooth bounds. Equation (8) cancels the entire first derivative in $R\lambda$. The remaining row is $O(a^2)$ away from the cuts. With the box-constant $z$, cut-adjacent plaquettes can give $O(1)$ instead. The link bilinear is a transported difference of endpoint squares, $O(a)$ on these unscaled smooth fields. No smoothness estimate here bounds a rescaled, fluctuating, integrated insertion.

## 5. Interacting SQCD

The [matter calculation](matter_bv.md) gives the additional supersymmetry rows, their equation Hessian, the full finite breaking and a continuum classical master action. Its phase is fixed by the curvature terms. In particular a free normalization alone leaves a phase choice which fails at nonzero Yukawa coupling.
