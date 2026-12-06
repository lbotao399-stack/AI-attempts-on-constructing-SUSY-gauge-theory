# Rotation of the signed Wilson equation-of-motion contact

Human operator Renko6626. Derivation by OpenAI Codex, independent research lane for Issue #300. This calculation controls one gauge-invariant source coefficient on the original finite regulator for every physical rotation. The source uses two insertions of the Wilson equation of motion and an adjoint link joining the endpoints. The estimate reaches a spinor-valued first derivative of a contact. The accompanying local-singlet calculation treats products of local gauge-invariant odd fields.

## Original insertion and normalization

Use the canonical dimensionless Wilson matrix $D$ on the original periodic spatial and antiperiodic temporal spin lattice of spacing $a$. Write $K=CD$, with $C^T=-C$ and $K^T=-K$, and take Euclidean Hermitian Clifford matrices. Use measure $\exp(-\chi^T K\chi/2)$, and write $p(U)$ for its oriented vacuum Berezin coefficient. With the corresponding Berezin orientation it is the canonical signed Pfaffian. The orientation cancels from every normalized expression below. The two-field coefficient on nonsingular $K$ is $p(U)K^{-1}$. For a two-variable block with $K_{12}=k$, the ordered expectation of $\chi_1\chi_2$ is $-1/k=(K^{-1})_{12}$, fixing the sign. The single-insertion Ward identity in the pinned semi-chiral packet gives the same contraction by differentiating the second endpoint. [Wilson action and equation (34)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/44c89a1f7d6e4ab8d8e8e6228d50ba05534dd0c5/n1/research/november_semichiral_supercurrent_contacts_20261201/supercurrent_semichiral_composite_ward.md#L364-L368)

Set $\eta=D\chi$. Since $D^TC=CD$, the insertion satisfies

$$
 \int d\chi\,e^{-\chi^T K\chi/2}\ \eta(x)\eta(y)^TC
       = p(U)D_{xy}. \tag{1}
$$

Indeed $D K^{-1}D^TC=D$. Both sides of (1) are polynomials before division. For arbitrary fixed links replace $D$ by $D+tI$, invertible for all but finitely many $t$, then evaluate the polynomial identity at $t=0$. This retains every zero-mode sector. A sector where the vacuum Pfaffian vanishes has zero coefficient for this particular insertion. Use canonical dimensions $\chi_{\rm phys}=a^{-3/2}\chi$ and $\eta_{\rm phys}=a^{-5/2}D\chi$. The coefficient of the two physical endpoints is $a^{-5}p(U)D_{xy}$.

For coincident positions use identity color transport. For adjacent positions close (1) with the reverse adjoint bond $P_{yx}$. The matrix $D_{xy}$ contains the forward transporter. Take the normalized color trace $\operatorname{tr}_{\rm adj}/3$. Components at larger separation vanish by (1) for any choice of closing path. Equivalently define the observable using only the coincident site and the oriented bonds. The result is a gauge-invariant polynomial. Distinct directions have distinct neighbors for $N_\mu\ge3$. Work in an interior Euclidean chart containing the projected support of the test, its rotated copy and their one-step neighborhoods. Every contributing bond avoids the antiperiodic seam. At $x=y$ the mass and Wilson diagonals act trivially on color. For $x,y$ adjacent the normalized color trace cancels the inverse color matrices for every $U$. Integrating (1) against the original $e^{-S_g}dU$ therefore contributes precisely the signed vacuum $Z$. We use the model wherever $Z\ne0$. On the standard thermal Wilson transfer interval $0<\kappa<1/6$, $Z>0$ is supplied by the original physical trace. This argument works at arbitrary gauge coupling in that domain. [Original transfer proof, equations (20)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md#5-physical-thermal-traces-the-temporal-holonomy-and-all-source-insertions)

## Exact stencil on a compact matrix test

Let $F\in C_c^\infty(\mathbb R^4\times\mathbb R^4,\operatorname{End}(S))$ pair by spin trace. Insert both four-volume elements $a^8$ and put $m=m_0/a$ for the canonical dimensionless Wilson mass $m_0$. Use $\tau_{\pm\mu}F(x)=F(x,x\pm ae_\mu)$, $F_0(x)=F(x,x)$ and

$$
 d_\mu F=(\tau_{+\mu}F-\tau_{-\mu}F)/(2a),\qquad
 b_\mu F=(\tau_{+\mu}F-2F_0+\tau_{-\mu}F)/a^2 .
$$

Write $v_\mu,r_\mu$ for constant vector and Wilson hopping coefficients. The original Wilson regulator has $v_\mu=r_\mu=1$. The same algebra applies to the indicated diagonal anisotropic Wilson stencil provided $CD$ remains skew and its own partition function is nonzero. Equation (1) and the color trace give the exact pairing

$$
 W_a(F)=a^4\sum_{x\in a\mathbb Z^4}\operatorname{tr}_S
  \left[m F_0 + \sum_\mu v_\mu\gamma_\mu d_\mu F
       -\tfrac a2\sum_\mu r_\mu b_\mu F\right](x). \tag{2}
$$

Here $a^8 a^{-5}D=a^4(D/a)$ in the kernel contraction. Thus each centered difference approximates a derivative in the **second** variable. The sign of the Wilson term in (2) follows from $2-T-T^{-1}$. The free stencil in (2) comes from exact contraction of both equation-of-motion insertions inside the interacting integral. Its derivation depends on these specific insertions.

## Uniform finite-box rotation error

Let $S$ be a unitary lift of $R\in SO(4)$ with $S\gamma(u)S^{-1}=\gamma(Ru)$ and $S^TCS=C$. A physical spinor transforms by $S$ and its charge-conjugate row by $S^{-1}$. Set

$$
 F^S(x,y)=S F(R^{-1}x,R^{-1}y)S^{-1}.
$$

Write $M_j=\sup_{x,y,\ |u|=1}\|\partial_{2,u}^j F(x,y)\|_{1}$ in the spin trace norm. Select reference scalars $v,r$ and put

$$
 h(x)=\operatorname{tr}_S\left[
 m F(x,x)+v\sum_\mu\gamma_\mu\partial_{2,\mu}F(x,x)
 -\tfrac{ar}{2}\Delta_2 F(x,x)\right],
$$

where partial derivatives act before restriction to the diagonal. The same expression for $F^S$ equals $h(R^{-1}x)$ by the Clifford intertwiner. If the first projection of the support lies in a ball of radius $H$ centered at the rotation origin, each orientation uses at most $a^{-4}(2H+a)^4$ lattice sites. Put $V_a=(2H+a)^4$ and

$$
 B_a=\sum_\mu \left[
 |v_\mu-v|M_1+\tfrac a2|r_\mu-r|M_2+
 \tfrac{a^2}{6}|v_\mu|M_3+\tfrac{a^3}{24}|r_\mu|M_4\right].
$$

For integers $s\ge3$, write $c_s=(2\pi)^{-2s}\sum_{n\in\mathbb Z^4\setminus\{0\}}|n|^{-2s}<\infty$. Then

$$
 \boxed{|W_a(F^S)-W_a(F)|\le 2V_a B_a+
             2c_s a^{2s}\|(-\Delta)^s h\|_{L^1(\mathbb R^4)}.} \tag{3}
$$

The centered difference error in each direction has trace norm at most $a^2M_3/6$. Taylor expansion through degree three in the centered second difference gives error at most $a^2M_4/12$. Both follow by applying Taylor's integral formula to $F(x,x+tu)$. Since $\|\gamma_\mu\|_{\rm op}=1$, each remainder after spin trace has the same bound. Replacing the coefficients by $v,r$ in the two leading derivatives costs the first two terms in $B_a$. This bounds the discrepancy between (2) and the sampled $h$ by $V_aB_a$ in each orientation. Poisson summation for the Fourier convention $e^{-2\pi i kx}$ bounds the sampling error by $c_s a^{2s}\|(-\Delta)^s h\|_1$ in each orientation. The two continuum integrals agree and rotations preserve this norm. These steps prove (3). Dependence on mass tuning remains in $h$. At bounded dimensionless bare mass and $v_\mu=r_\mu=v=r=1$, (3) is $O_F(a^2)$. The quadrature term is $O_F(a^{2s-1})$. The constants are independent of physical volume once both supports and their bonds fit.

## Sharpness and mixing

Take a radial $0\le\phi\in C_c^\infty(\mathbb R^4)$ with $\int\phi>0$ and a radial compact cutoff in $z=y-x$ identically one on a ball containing the one-link offsets. Use

$$
 F(x,y)=\tfrac14\phi(x)\gamma(u)(u\cdot z)^3
$$

times this cutoff, with $u=e_1$. The mass and even Wilson terms vanish. The spin trace gives $W_a(F)=a^2 S_a(\phi)\sum_\mu u_\mu^4$ at $v_\mu=1$, where $S_a(\phi)=a^4\sum_x\phi(x)$. A rotation taking $u$ to $(e_1+e_2)/\sqrt2$ therefore gives an exact difference of $-a^2 S_a(\phi)/2$. This makes the signed $O(a^2)$ bound sharp on a fixed smooth physical test even with the standard isotropic action.

On the same support the linear test $\tfrac14\phi\gamma(e_i)z_i$ gives $v_i S_a(\phi)$. Rotating $e_i$ to $e_j$ reads off $v_j-v_i$ times $S_a(\phi)$ exactly. The quadratic scalar test $\tfrac14\phi I z_i^2$ similarly reads off $-a(r_j-r_i) S_a(\phi)$. These tests distinguish the orders of the velocity and Wilson anisotropies in this contact.

Equation (2) fixes the contact normalization by the original equation of motion. Multiplying endpoints by scalar source renormalizations multiplies the entire bound by their absolute product. Extra terms from a matrix mixing these insertions with independent physical fields contribute their own rotated functional differences, including the failure of the mixing matrix to intertwine the spin actions. Their tuning and size remain open. Spatial and temporal gauge anisotropy can change the signed vacuum without changing (2), since the fixed-link identity precedes gauge integration. The scalar Wilson mass can require a local contact subtraction to define this observable's continuum value. Its quadrature error in (3) is explicit. Rotating a supported test in a common chart keeps the original thermal boundary data. Distinct-point propagating local correlators, general counterterms and the common D10 four-space hierarchy still require dynamical estimates.
