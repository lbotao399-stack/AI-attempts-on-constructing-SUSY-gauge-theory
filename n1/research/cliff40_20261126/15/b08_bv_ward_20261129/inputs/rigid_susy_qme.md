# The rigid supersymmetry master equation through quintic field degree

Fix the periodic four-corner regulator with $SU(2)$ links, the massless blocked adjoint gluino and zero external flux. Work at the identity links on a square lattice of odd period $N$, including $N$ divisible by three. Use lattice cell units. Write the group link as $U=\exp(gA)$ in the weak-coupling expansion, with $g$ the original bare coupling and $\chi$ the original site gluino. The two independent commuting Weyl ghosts $\epsilon,\bar\epsilon$ contain the four supersymmetry components after Euclidean complexification. The odd translation ghost $\xi^\mu$ of Maggiore, Piguet and Wolf satisfies $s\xi^\mu=-2\epsilon\sigma^\mu\bar\epsilon$ in their Weyl matrix convention. [MPW, generalized BRS transformations and external action](https://arxiv.org/abs/hep-th/9507045) · [Project conventions](joint_bv.md#1-continuum-master-action)

**Theorem.** At each fixed odd $N\ge3$ there is a BV polynomial $W=\sum_{\substack{0\le j\le3\\\mathrm{coupling\ orders}}}g^j W^{(j)}$. On setting ghosts and antifields to zero it agrees through $g^3$ with the gauge and gluino action minus $\hbar$ times the logarithm of the original transverse-slice density, up to field-independent normalization. With the odd cotangent antibracket and its flat-coordinate BV Laplacian $\Delta$, it satisfies
$$
[g^j]\left\{\tfrac12(W,W)-\hbar\Delta W
       -2(\epsilon\sigma^\mu\bar\epsilon)\partial_{\xi^\mu}W\right\}=0,
\qquad 0\le j\le3 .
$$
Here $[g^j]$ extracts the indicated weak-coupling coefficient. The identities hold at every rigid-ghost and antifield degree for arbitrary $\hbar$, including the mixed Weyl-ghost coefficient with its equation-of-motion contact. $W^{(0)}$ solves the exact Gaussian QME. All momenta, including the constant gluinos and link logarithms, enter. Section 2 integrates out the nonconstant gauge ghosts. One constant conjugation ghost and its dual remain. Sections 3–4 identify the native cubic, quartic and quintic interactions. Section 7 keeps the Gaussian and the dressed first-order BV coefficient of §4 and matches the quantum density. The construction uses the inverse nonconstant Hessian at this period and the projector onto the constant fields.

With the native physical boundary also imposed at $g^4$, §10 gives a choice for which the entire residual at that order has one rigid ghost and depends only on the mean fields. Its coefficients are bounded by $C e^{-\kappa N}$ with $C,\kappa>0$ independent of $N$. Section 9 evaluates its scalar multiplier from the native flat determinant.

At the same fixed odd period, multiplying the physical density by a positive winding-loop factor permits an exact solution through fourth order after recomputing the lower master coefficients. On sufficiently large compatible periods, varying the plaquette stabilizer supplies a second solution. Both modified regulators retain a negative reflected gauge expectation in the weak-coupling-first torus limit. [Modified physical boundaries, measures and reflection tests](research/winding_density/README.md)

## 1. The native quadratic form

Use the centered representatives $k_\mu=2\pi j_\mu/N$, $|j_\mu|\le (N-1)/2$, with $\mu=1,\ldots,4$ in the oriented orthonormal frame. Fourier transformation is unitary in the site-counting norm and uses the same normalized plane waves in the continuum torus of cell side $N$. At $k\ne0$ take link vectors perpendicular to the lattice gradient $q_\mu=e^{\mathrm i k_\mu}-1$ in the Hermitian link metric. Write $H_g(k)$ for the four-corner gauge Hessian at the identity. It is positive on this transverse space by plaquette coercivity. In canonical variables the transverse boson quadratic form has Hessian $H_g(k)$. The subscript denotes the project's unit-coupling gauge action. [Gauge Hessian](gauge_block.md#3-gauge-invariant-action) · [Corner average](plaquette_rotations.md#2-an-exactly-invariant-four-corner-action)

Multiplication of each component by $e^{-\mathrm i k_\mu/2}$ sends the transverse space to the perpendicular of the real vector with components $2\sin(k_\mu/2)$. Rotate its unit direction to $k/|k|$ through the smaller angle in their real plane, fixing the orthogonal complement. Use the identity when the directions coincide. Their scalar product is positive. Denote the resulting isometry, including the component phases, by $J_k$. It respects opposite-momentum complex conjugation. The field substitution from lattice to continuum transverse variables is
$$
 A(k)\longmapsto J_k\,H_g(k)^{1/2}A(k)/|k|.
$$
The continuum transverse Hessian is $|k|^2\mathbf1$. At $k=0$ keep all four link coefficients and use the identity.

Let $D(k)$ be the native site Dirac symbol of the smooth covariant average $B$ in the [physical heat factorization](fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino), $C$ its Majorana pairing and $\not k$ Clifford multiplication by $k$. Its flat sampling weight is the product of Craig's even one-dimensional weights $\kappa$. For nonzero real $k$ the blocked propagator exists, and $D+D^\dagger=D^\dagger D$. Thus the Hermitian part of $D$ is positive definite. If $(\mathrm i\not k)^{-1}D$ had a real eigenvalue $b$ with eigenvector $u$, then $u^\dagger D u=b u^\dagger\mathrm i\not k u$ would have zero real part. Its principal square root therefore exists. Use
$$
 T_\chi(k)=\big[(\mathrm i\not k)^{-1}D(k)\big]^{1/2},
 \qquad T_\chi(0)=\mathbf1 .
$$
For the skew Fourier kernels $K(k)=C\,\mathrm i\not k$ and $M(k)=CD(k)$ the Majorana transpose law is $K(-k)^T=-K(k)$ and $M(-k)^T=-M(k)$. Consequently $(K(-k)^{-1}M(-k))^T K(k)=K(k)K(k)^{-1}M(k)$. Holomorphic functional calculus gives
$$
 T_\chi(-k)^T K(k)T_\chi(k)=K(k)T_\chi(k)^2=M(k).
$$
This is a bilinear congruence. The low-momentum maps recover the physical free multiplet. Along real $k\to0$ the native symbol has $D(k)=\mathrm i\not k$ up to a term bounded by $C_1|k|^2$, and the transverse gauge Hessian differs from $|k|^2$ times the transverse identity by at most $C_2|k|^3$ after the link-frame identification. Thus both substitutions converge to the identity in the common low-momentum frames. [Site Schur operator](blocked_gluino.md) · [Free physical pole](mixed_ward.md#4-free-algebra-and-an-exact-polarization)

## 2. Elimination of the nonconstant gauge ghosts

Take the minimal, pure-vector MPW master action, with the matter and axial variables set to zero. In their common $1/g^2$ action convention substitute $gA,g\chi,gc$ for their connection, gluino and local gauge ghost, respectively, and substitute the inverse factors in the dual coordinates. This gives the physical gluino kinetic term $\chi^TC\not\partial\chi/2$ and the canonical gauge kinetic term. In particular their gluino-antifield term $-g^2(\epsilon\lambda^*-\bar\epsilon\bar\lambda^*)^2/2$ retains coefficient $-1/2$ in the rescaled duals. It implements closure after the auxiliary field has been eliminated. The term $-2\mathrm i(\epsilon\sigma^\mu\bar\epsilon)A_\mu$ in the gauge ghost variation is retained. [MPW external action](https://arxiv.org/abs/hep-th/9507045) · [Rigid and gauge terms](joint_bv.md#1-continuum-master-action)

Restrict the rescaled action through order $g$ to the same finite, symmetric Fourier cube for fields, ghosts and their duals. Continuum vertices conserve momentum as an integer equality in this cube. The free field and antifield differential is linear at fixed rigid ghosts and preserves every momentum, including zero. Hence its bracket with restriction of the cubic vertex equals the restriction of its continuum bracket. This proves the classical identity through first order. The finite $\Delta$ of the free action vanishes. The SUSY variations of fields have off-diagonal linear field blocks, the translations have vanishing trace by $k,-k$ pairing, and the constant-coefficient antifield square has zero Laplacian. Each contraction in $\Delta$ of the first interaction coefficient traces two slots of the alternating adjoint structure tensor. It vanishes before the momentum sum. This proves the QME for the finite reference to the same order.

For every nonzero momentum decompose the continuum gauge field into its longitudinal and transverse parts. In the longitudinal field/antifield and nonconstant gauge ghost/antifield pairs take the BV integration subspace
$$
 A_{\parallel}=0,\qquad c^*_{\ne0}=0 .
$$
Integrate the remaining **odd** longitudinal antifields and nonconstant ghosts. At $g=0$ their pairing is $A^*_\parallel\partial c_{\ne0}$ with invertible coefficient on every nonzero mode. The other longitudinal-antifield term is linear in that antifield and supplies the supersymmetry gauge compensation. Berezin translation evaluates the free integral, with a nonzero field-independent determinant. At first order expand the exponential with one insertion of the order-$g$ vertex. This is a finite prescription for every antifield coefficient. Berezin integration of a total odd derivative vanishes, giving BV Stokes and the reduced QME. The rigid-ghost derivative commutes with these integrations. The surviving ghost $c_0$ generates simultaneous color conjugation at the interacting order. Its antifield couples already at zero coupling to the mean of $-2\mathrm i(\epsilon\sigma^\mu\bar\epsilon)A_\mu$. On gauge-invariant physical probes its vertical action vanishes. At $g=0$ the physical variations are independent of $c_0$, so the conjugation pair can also be suppressed for the free QME.

Turn off the sources, rigid ghosts, antifields and $c_0$. The longitudinal determinant divided by its free value has no coefficient of $g$. Its linear term is the trace of a free longitudinal inverse followed by $\operatorname{ad} A$ and the longitudinal projection, whose color trace is zero. What remains is precisely the continuum transverse physical quadratic and cubic polynomial on the retained modes. Pull it and its master extension back by the two substitutions of §1 with inverse transposes on the duals. They have a constant Berezinian. In particular, the free translation on an elementary Fourier component is generated by $\partial_\mu=\mathrm i k_\mu$ in cell units. MPW's field variation contains $-\mathrm i\xi^\mu\partial_\mu$. Exponentiating $\partial_\mu$ through one cell gives the microscopic shift, including on products by the algebra homomorphism. The proof uses the derivation on the individual fields.

## 3. The interacting cubic coefficient with the physical density

Near the identity use the transverse slice in the compact link logarithms. The mean-zero vertex gauge parameters map isomorphically to the longitudinal directions at the identity. The local slice theorem here follows by the finite-dimensional inverse function theorem and leaves the constant color rotations. The induced density in this slice is smooth. The normalized Haar Jacobian, orbit-coordinate Jacobian, and positive gapped factor $\mathcal W(L[U])$ each have zero coefficient linear in $gA$ because they are invariant under simultaneous adjoint conjugation and $\mathfrak{su}(2)$ has no nonzero invariant linear functional. The change of site gluino frame is an adjoint rotation of determinant one. The fixed admissibility inequalities contain a neighborhood of the vacuum. Thus the actual ghost-free exponent through order $g$ is the Taylor expansion of $S_g[\exp(gA)]/g^2+\chi^TCD[\exp(gA)]\chi/2$, up to a constant. [Haar density and fermion factor](fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino) · [Local gauge slice](quartic_compatibility.md#10-the-fifth-order-identity-on-a-fixed-periodic-lattice)

Let $V$ be the native physical coefficient of $g$ minus the pulled-back physical coefficient from §2. Both are cubics invariant under integer translations and simultaneous color rotations. On the constant fields their gauge cubics vanish and their gluino cubics both equal $\chi^TC\gamma^\mu[A_\mu,\chi]/2$ with site integration understood. This uses the first Schur derivative on the native constant modes. [Constant-mode computation](constant_quartic.md#2-the-non-abelian-gluino-kernel)

Write $z$ for all nonconstant transverse link and site gluino modes and $V_r$ for the part of $V$ of degree $r$ in $z$. The constant comparison gives $V_0=0$. Momentum conservation modulo the reciprocal lattice gives $V_1=0$, since the other two legs of such a monomial would be constant. The physical Gaussian Hessian $H$ on $z$ is invertible. Take the quadratic field correction $F$ on $z$, zero on the constants, by raising the graded derivative with this Hessian:
$$
 F=H^{-1}\left(\tfrac12\,\mathrm d_z V_2+
                       \tfrac13\,\mathrm d_z V_3\right).
$$
Here the identification by the graded bilinear Hessian pairs the variation with the first derivative of the even action. Euler's homogeneous identity gives $\mathrm d S_2[F]=V_2+V_3$. Pull the master action of §2 back by $z\mapsto z+gF$ and its cotangent lift, fixing the ghosts and their duals. This constructs $W^{(1)}$ for the native cubic. The order-$g$ divergence of this field substitution is a color-invariant polynomial linear in an adjoint field and vanishes identically. Thus its quantum change of density contributes only at higher orders. Canonical covariance of the BV equation gives the theorem, including the like-chirality and mixed-chirality equations. In particular the construction also accounts for the cubic lattice vertices whose centered momenta sum to a nonzero reciprocal vector.

The inverse Hessian in $F$ depends on the period. The physical source identity for the original fine insertions retains its measured breaking terms. In a direct expansion of the quantum equation the cubic terms contribute the bracket in §4. Section 7 incorporates this bracket by canonical transport. [Finite-regulator Ward functional, Eq. (17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a949eb8410ecba2ff8633ac152ba785ae45e4f/n1/research/milestone25_20261124/regulated_ward_functional.md) · [Craig, reconstruction](https://arxiv.org/abs/2610.09093) · [Witten, zero modes and insertions](https://arxiv.org/abs/2611.05051)

## 4. Classical closure through fifth field degree

The same full rigid-ghost classical master equation can be matched through $g^3$ at this fixed cutoff. Use the continuum action in §2 and eliminate also its transverse modes outside the retained Fourier cube, at tree level. Set their antifields to zero and solve their stationarity equations together with the equations for the odd gauge pairs of §2. On every exterior mode the free physical Hessian is invertible. The longitudinal antifield coupling to the gluino is removed by the same triangular shift of the nonconstant ghost. At zero coupling the high stationary fields vanish because momentum is preserved. The implicit equations now determine each coefficient recursively. Every internal tree momentum is a sum of external momenta. At order $g^j$ the interacting vertices are cubic or quartic, of orders $g,g^2$ respectively. Only finitely many exterior modes occur at each order for the fixed retained cube. This defines the stationary coefficients without an infinite determinant.

At the stationary values the bracket term of every eliminated canonical pair vanishes, since one of its two derivatives is a stationarity equation. Derivatives in the retained variables or rigid ghosts differentiate the original action at these values. The continuum classical identity therefore descends coefficientwise. Equivalently, enlarge the auxiliary Fourier cube beyond all internal tree momenta at the order being evaluated. At vanishing ghosts and antifields, integer-momentum conservation gives zero high stationary fields on constant physical data. The constant restriction of the reference action is exactly the dimensionally reduced classical action.

Apply the constant-field substitution of the [fifth-degree calculation, §9](quartic_compatibility.md#9-fifth-field-order-on-constant-links-and-gluinos) on the constant coordinates and the identity on the nonconstant coordinates. In that calculation the link logarithm is $a_\mu=gA_\mu$ on the constant modes, $d(a)=\gamma^\mu\operatorname{ad}a_\mu$, and $f_3,c$ are the cubic link polynomial and scalar determined by the constant Dirac kernel. In the geometric variables the substitutions needed through fifth field degree are
$$
 a\longmapsto a+f_3(a),\qquad
 \chi\longmapsto [1+c\,d(a)^2/2](1-D(a)/2)^{1/2}\chi .
$$
The sign of the first gluino correction follows from $[t^2]D(ta)=-d(a)^2/2$. For the four-corner action each constant plaquette begins quadratically and the free plaquette convolution kills its constant quadratic coefficient. Its squared term has no coefficient below field degree six. Simultaneous inversion makes the constant curvature action even. Hence the cited constant-field matching through fifth degree applies here. The order-$g$ divergence of this extra substitution also vanishes by color invariance.

At each successive order $g^j$, $1\le j\le3$, subtract the resulting physical coefficient from the native one and decompose the difference by degree in the nonconstant field $z$. Its degree-zero part vanishes by constant matching and its degree-one part by lattice translation. For each part of degree $r\ge2$ add $g^jH^{-1}\mathrm d_z V_r/r$ to the nonconstant field substitution. Its contribution at this order is exactly $g^jV_r$ through the physical quadratic form. Every such correction vanishes at $z=0$, preserving the next constant comparison. Take the cotangent lift at every step, including its action on the constant-field antifields whenever the substitution depends on constant fields. The resulting tree master action matches the physical interactions through quintic field degree and satisfies the rigid-ghost classical equation through $g^3$. Its order-$g$ term includes the preceding constant gluino substitution. It still satisfies the quantum conclusion of §§1–3. All estimates in this construction are at fixed $N$.

With the constant conjugation pair retained, the next quantum coefficient has prescribed physical boundary value. In logarithmic coordinates one link already contributes
$$
 [g^2]\left(-\hbar\log\left[\frac{\sin(g|A|/2)}{g|A|/2}\right]^2\right)
 =\hbar |A|^2/12 .
$$
The norm is the same Pauli norm. The gauge-slice Jacobian and the quadratic variation of $\log\mathcal W(L)$ must be included along with this term. For a coefficient $W^{(2)}$ of $g^2$ the required inhomogeneous equation is
$$
 (W^{(0)},W^{(2)})-\hbar\Delta W^{(2)}
 -2(\epsilon\sigma^\mu\bar\epsilon)\partial_{\xi^\mu}W^{(2)}
 =-\tfrac12(W^{(1)},W^{(1)}).
$$
The tree construction solves its coefficient of $\hbar^0$.

## 5. A test on the original compact links

Use cell units on an even torus, including $6\mid N$. For this test let $\eta$ denote the full commuting spinor ghost of Suzuki's endpoint rule, and use the left-odd physical normalization of the [regulated Ward functional](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a949eb8410ecba2ff8633ac152ba785ae45e4f/n1/research/milestone25_20261124/regulated_ward_functional.md). In the project's anti-Hermitian link coordinates the tangent is $g/2$ times the sum of the left and right endpoint multiplications by $\chi^T C\gamma_\mu\eta$. The accompanying bare gluino variation is proportional to the oriented clover curvature with factor $1/g$. Haar divergence of the link part is zero because the two endpoint multipliers are independent of the differentiated link. The fermion Berezin divergence of a gluino variation depending only on curvature is zero. The physical density still contains the gapped heat factor. [Suzuki, Eqs. (4.2)–(4.6), (5.1)–(5.5)](https://arxiv.org/abs/1202.2598)

Let $x^1$ be the integer first site coordinate, $T_3=-\mathrm i\sigma_3/2$ the third Pauli generator, $\vartheta$ a single odd test variable, and $u$ a constant spinor. Take
$$
 U_2(x)=\exp[(-1)^{x^1}tT_3],\qquad U_1=U_3=U_4=\mathbf1,
 \qquad \chi(x)=\vartheta(-1)^{x^1}uT_3 .
$$
For sufficiently small $t$ these are interior admissible links. The two forward and two backward faces in the oriented $12$ clover cancel exactly. All other clovers vanish. The link-1 variation is zero by cancellation of its endpoints. The variations of links 3 and 4 give zero action derivative by reflection of their respective axes. The link-2 variation differentiates the parameter $t$. The fermion term contributes zero because $Q\chi=0$ and any term with two copies of $\vartheta$ vanishes. Thus the coefficient linear in the rigid ghost of the tree Ward variation is
$$
 \frac{\vartheta}{g}(u^TC\gamma_2\eta)\,\frac{\mathrm d S_g[U(t)]}{\mathrm dt}.
$$
Every signed-corner skew plaquette in the $12$ plane has norm $2|\sin t|$ and alternating first-axis momentum. Its color is parallel, so the covariant convolution on it is multiplication by $L_s(\pi,0,0,0)=4$. With $V=N^4$ the plaquette part of $S_g$ is exactly $32V\sin^2t$. The remaining curvature square vanishes at $t=0$ and has nonnegative second derivative there. Therefore $S_g''(0)\ge64V$. The Grassmann coefficient is nonzero for $u^TC\gamma_2\eta\ne0$ and sufficiently small $t>0$. The continuous coefficient remains nonzero in a neighborhood. In the connected analytic vacuum chart the site determinant is nonzero on arbitrarily small noncommuting constant links, so the neighborhood contains an open set of positive massless gauge weight. [Scalar symbol](gauge_block.md#1-reproducing-the-scalar-and-link-blocks) · [Four-corner action](plaquette_rotations.md#2-an-exactly-invariant-four-corner-action) · [Invertible constant samples](fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino)

On this Fourier character every reciprocal image with a nonzero transverse index has zero weight. Indeed $\widehat\kappa(p)=[2\sin(p/2)/p]^3\widehat\beta(p)$, where $\beta$ is Craig's even smoothing function of integral one. At longitudinal index $n\in\mathbb Z$ put $p=\pi(2n+1)$. The noncontact term in the inverse site Dirac matrix is $-\mathrm i\gamma_1|\widehat\kappa(p)|^2/p$. The involution $n\mapsto-n-1$ sends $p$ to $-p$ and cancels an absolutely convergent series, leaving the contact $1/2$ and hence $D(\pi,0,0,0)=2\mathbf1$. Keeping the endpoint link transformation, the linear Ward equation fixes the required gluino variation in this channel. Its coefficient of $(-1)^{x^1}tT_3$ must be $H_g(\pi,0,0,0)_{22}\gamma_2\eta/(2g)$, where $H_g(\pi,0,0,0)_{22}=S_g''(0)/V$. Indeed the left-odd variation of the kinetic term to first gluino degree is $-\chi^TCD\,Q\chi$. [Smooth weight](constant_quartic.md#1-craigs-connection-to-second-order) · [Analyticity at the vacuum](massless_partition_bound.md#2-a-holomorphic-site-pfaffian-on-radial-lines-of-link-logarithms)

## 6. Gauge covariance of the infinitesimal translation

For the specific choice that time one should give covariant one-link transport on a site gluino, take the unitary shift $(T_{U,\mu}\chi)(x)=\operatorname{Ad}U_\mu(x)\chi(x+\hat\mu)$. Near the identity on an odd torus its principal logarithm is smooth and gauge covariant. At a transverse crossing of the centered Fourier interval its first variation is large. For a link-log variation with Fourier component $A_\mu(p-k)$, its matrix element from $k$ to $p$ for distinct shift eigenvalues is
$$
 \frac{\mathrm i(p_\mu-k_\mu)e^{\mathrm i k_\mu}}
      {e^{\mathrm i p_\mu}-e^{\mathrm i k_\mu}}\,
      \operatorname{ad}A_\mu(p-k).
$$
This follows from the divided difference of the logarithm on the two free eigenspaces. For $k_\mu=\pi-\pi/N$, $p_\mu=-\pi+\pi/N$ the scalar modulus is $\pi(1-1/N)/\sin(\pi/N)\ge N-1$. Gauge covariance forces the same derivative on an infinitesimal pure-gauge field for any extension agreeing with this free generator: conjugation of the generator gives the commutator with the vertex gauge parameter, while the link-log variation is its forward difference with the appropriate sign.

A global single-valued continuous gauge-covariant logarithm of this particular shift fails already on flat links. Put $\exp(\theta T_3)$ on the first-axis links crossing one seam and the identity elsewhere. The links form a closed loop for $0\le\theta\le4\pi$. The common Cartan stabilizer forces any covariant logarithm to preserve the fixed positive-charge color line after complexification. On that line the directed cycle has determinant $(-1)^{N-1}e^{\mathrm i\theta}$ on each of the $N^3$ coordinate lines. For $d$ spin components its determinant has winding $2dN^3$. The exponential of the trace of a continuous single-valued logarithm has zero winding. This obstructs the strict logarithm on covariant fields. Closure modulo gauge and equations of motion, or restoration of continuum translations with a deformed cutoff generator, has different hypotheses.

## 7. Matching the quantum density through order three

**An exact finite-dimensional reference.** Before the nonlinear substitutions of §§3–4, the reduced Gaussian of §2 splits by momentum into the constant and nonconstant sectors. In its constant sector insert the full dimensionally reduced MPW action with the physical fields $A_0,\chi_0$, their antifields, $c_0,c_0^*$ and the same rigid ghosts. Here $A_0,\chi_0$ are the mean fields, with duals in the corresponding volume pairing. Leave the entire nonconstant Gaussian BV action in the other summand. Each summand solves the QME, the dynamical canonical pairs are disjoint, and the translation-ghost differential acts by a derivation. Their sum therefore solves the QME for every $g$ as a formal action. Its physical part is the nonconstant quadratic form plus the constant Yukawa and commutator-square terms. [Reduced MPW quantum equation and normalization](zero_mode_quantum.md#3-exact-quantum-master-equation-after-gaussian-blocking)

First restore the **entire** first-order master action of §2, including its residual conjugation action on the nonconstant fields. Let $V$ in this paragraph be the reduced Fourier reference coefficient of $g$ from §2 minus the corresponding coefficient of the split reference. Work in the same linear frames. Both coefficients are homogeneous cubics in the dynamical fields, ghosts and antifields, with the rigid ghosts as coefficients. At first order the Gaussian Berezin integral in §2 can also contract a pair of nonconstant variables at a single cubic vertex. Its two color indices give zero against the alternating structure tensor. On the constant sector the two cubics therefore agree, including all antifields. Integer momentum conservation excludes terms with a single nonconstant field or antifield.

Let $d$ act on a functional by $(W^{(0)},\,\cdot\,)-2(\epsilon\sigma^\mu\bar\epsilon)\partial_{\xi^\mu}$. The Gaussian classical equation gives $d^2=0$. The first-order equations and the vanishing color traces give $dV=0$. Take $z^\ddagger$ to be the antifields of the nonconstant physical variables $z$. The pairs
$$
                      (z^\ddagger,dz^\ddagger)
$$
are linear coordinates on their sector over the rigid ghosts. In fact $dz^\ddagger$ is the signed invertible physical Hessian applied to $z$, plus a linear expression in $z^\ddagger$. In these coordinates define an odd derivation $h$ by $h(dz^\ddagger)=z^\ddagger$, $h(z^\ddagger)=0$, zero on every variable of the constant and rigid sectors. On a monomial of total nonconstant degree $r$,
$$
                         (dh+hd)V_r=rV_r .
$$
The equality follows on the two coordinate generators from $d^2=0$, and on the other variables from the Gaussian splitting. Thus the odd cubic $K=\sum_{\substack{r=2,3\\\mathrm{nonconstant\ degrees}}}hV_r/r$ satisfies $dK=V$. It is a color singlet. The flat $\Delta K$ is an invariant linear polynomial in the adjoint-valued dynamical variables, hence zero. The canonical flow generated by $gK$, with sign chosen to give the increment $g\,dK$, transports the QME exactly and restores every first-order coefficient. One can include the dual to $\xi^\mu$ during the flow so its bracket generates the displayed rigid-ghost differential. The flow fixes the rigid ghosts. This proof needs only the inverse nonconstant **physical** Hessian. It introduces no determinant of infinitely many modes.

For precision about conjugation, factor the flow into three successive flows whose generators sum to $K$. At zero rigid ghosts the missing gauge term is $\langle z^\ddagger,[c_0,z]\rangle$. Its primitive from $h/2$ is linear in $c_0$ and quadratic in $z^\ddagger$. Apply its flow first. It shifts $z$ by an expression linear in $g,c_0,z^\ddagger$ and shifts $c_0^*$ by an expression quadratic in $z^\ddagger$. The term of the shifted $S_2$ with one antifield is exactly $g\langle z^\ddagger,[c_0,z]\rangle$. Higher shear terms in $S_2$ and the change of the constant ghost action have at least two antifields. Next apply the primitive of the ghost-free physical cubic. It is the cotangent lift of a color-equivariant field vector. Finally apply the remainder of $K$, which vanishes when all rigid ghosts vanish. These flows have zero BV Laplacian separately. The pure conjugation generator at one physical antifield now acts on every field. All subsequent field substitutions are equivariant and preserve this action.

With $\epsilon=\bar\epsilon=0$ the longitudinal integral of §2 has no translation-ghost insertion in the first-order vertex. The free translation preserves the transverse and longitudinal spaces separately. The primitive $h$ sends $z$ to the signed inverse Hessian applied to $z^\ddagger$ and is independent of $\xi$. The preceding two surviving flows thus commute with the original continuous Fourier translations. The later field substitutions commute with integer lattice translations. On physical fields the pure translation generator becomes conjugate by these field substitutions to $\partial_\mu$ of §2. Its one-cell flow is the original site shift for the full conjugate and agrees through $g^3$ for its truncation.

**Classical part of the physical boundary.** Each primitive above has at least two nonconstant slots. Its flow at vanishing ghosts and antifields fixes pure constant physical data. Indeed there the induced field variation is the derivative with respect to a physical antifield, and this still contains a nonconstant factor. The physical slice of zero ghosts and antifields is preserved by ghost number. The reference consequently has exactly the reduced physical action on the constants. Apply the same linear frames, constant gluino dressing and first-order field correction as in §§1–4. At each subsequent order the constant comparison of §4 applies. The nonconstant correction $H^{-1}\mathrm d_z V_r/r$ matches the remaining tree coefficient. Use the cotangent lift on **all** physical fields, including the constant antifields. The first-order divergence vanishes. The result reproduces the dressed first-order master coefficient of §4. The undressed transformation of §3 gives the same physical cubic. Its one-antifield coefficient differs by the constant gluino change $\chi_0\mapsto\chi_0-g\,d(A_0)\chi_0/4$ to this order.

**Prescribed physical density.** In the flat coordinates of the transverse logarithmic slice, let $\rho_{\rm nat}$ denote the physical density with its vacuum value divided out. It is the product of the link Haar Jacobians, the normalized orbit Jacobian and $\mathcal W(L[\exp(gA)])/\mathcal W(L[1])$. Here $L$ is the gapped Schur operator. The slice Jacobian is obtained by differentiating the longitudinal gauge condition with respect to the mean-zero vertex parameters. In the orthogonal projection onto longitudinal links, identify the range with the mean-zero vertex space by the inverse vacuum gradient. Let $M_j$ be the coefficient of $g^j$ in this projected orbit derivative, with the same identification at every order. $M_0$ is invertible. On a link from $x$ to $y$ the first three coefficients before projection, acting on the vertex parameter $\omega$, are
$$
 \omega_x-\omega_y,\qquad
 -\tfrac12[A,\omega_x+\omega_y],\qquad
 \tfrac1{12}[A,[A,\omega_x-\omega_y]] .
$$
They follow by differentiating $\exp(tg\omega_x)\exp(gA)\exp(-tg\omega_y)$ in logarithmic coordinates at $t=0$. The block determinant of the map from transverse slice and orbit coordinates gives the product of the link Haar factors and $\det M/\det M_0$. The site-gluino frame rotation has determinant one. In particular the prescribed one-loop quadratic coefficient, before any matching transformation, is
$$
\begin{aligned}
 -[g^2]\log\rho_{\rm nat}
 ={}&\sum_{\substack{(x,\mu)\\\mathrm{oriented\ links}}}\frac{|A_\mu(x)|^2}{12}
 -\operatorname{tr}\!\left(M_0^{-1}M_2-\tfrac12(M_0^{-1}M_1)^2\right)\\
 &-\left.\tfrac12\frac{\mathrm d^2}{\mathrm dt^2}
           \log\mathcal W(L[\exp(tA)])\right|_{t=0}.
\end{aligned}
$$
The trace is on mean-zero site parameters. The third-order coefficient is defined by the third derivative of the same positive density. These derivatives exist at fixed $N$. Craig's smooth interpolation and the uniformly gapped operator give smooth derivatives at large heat time. At small heat time differentiate the subtracted local parametrix to the required finite order on this fixed smooth parameter family. Its remainder after the three four-dimensional heat coefficients is bounded by $C_N t$ with the same property for each of these parameter derivatives. The smoothing block terms can be differentiated in Duhamel's formula in trace norm. [Compact heat normalization](fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino) · [Link derivatives](gluino_gauge_response.md)

For an ordinary field substitution $\phi\mapsto\Psi(\phi)$, the quantum cotangent lift contributes $-\hbar\log\operatorname{Ber}D\Psi$ to the pulled-back master action. The Berezinian is the Jacobian for integration of the even and odd physical coordinates. This sign follows from pulling back $e^{-W/\hbar}$ with its measure. After the tree correction at order $j$, write $\rho_{\rm ref}$ for the current physical density obtained this way. For $j=2,3$ compute the actual discrepancy
$$
                    b=[g^j](\log\rho_{\rm nat}-\log\rho_{\rm ref}).
$$
It can include gluino terms from the previous field substitutions. Decompose it as $b_{p,q}$ by polynomial degree $p$ in the constant link components and $q$ in the constant gluino components; the coefficients can contain nonconstant fields. On the constant physical coordinates consider the vector field
$$
 Y=A_0\cdot\partial_{A_0}-\tfrac12\chi_0\cdot\partial_{\chi_0}.
$$
The dots are the Euler contractions on the $4\cdot3=12$ even and $4\cdot3=12$ odd coordinates. With the flat Berezin density,
$$
 \operatorname{div}Y=12+\tfrac12\,12=18,\qquad
 \operatorname{div}(b_{p,q}Y)=(18+p-q/2)b_{p,q}.
$$
The denominator is at least $12$, since $q\le12$. Apply the time-$g^j$ field flow of
$$
 \sum_{\substack{p,q\\\mathrm{constant\ field\ degrees}}}
           \frac{b_{p,q}}{18+p-q/2}\,Y .
$$
Its logarithmic Berezinian supplies precisely $g^j b$ at order $j$. The free physical action depends only on $z$, so this step preserves the physical tree coefficient at that order. At $j=2$ its effect at order $g^3$ on pure constant fields also vanishes. The constant Yukawa has one $A_0$ and two $\chi_0$ factors, hence $Y$ acts by $1-2/2=0$. Integer translation excludes a monomial with exactly one nonconstant leg. The remaining $g^3$ tree discrepancy is removed by the nonconstant correction of §4, after which the displayed divergence formula fixes the cubic density coefficient at $j=3$.

All operations are quantum canonical transports of the reference. In particular, the second-order bracket $\tfrac12(W^{(1)},W^{(1)})$ is included by the second Taylor coefficient of the transport. No cancellation is assumed between standalone Haar, orbit or heat terms. The transformation of the physical integration density has one explicit power of $\hbar$; the exact transported QME supplies every power in the stated coefficients. Its truncation gives the theorem. The original gluino and link variables are the arguments of the matched physical functional. The rigid transformations depend on the period and on field averages. At order $g^4$ the constant commutator-square action has $Y$-weight four and a new sixth-degree tree comparison enters. The compact integral over all link configurations, the fixed physical composite-source Ward identities, and their continuum limit require additional control.

Equivalently, take $S_{\rm BV}=W+\hbar\log\rho_{\rm nat}$ and keep $\rho_{\rm nat}$ in the physical integration measure. The BV Laplacian for the ambient Darboux density $\rho_{\rm nat}^2$ is $\Delta_{\rho_{\rm nat}}=\Delta+(\log\rho_{\rm nat},\,\cdot\,)$. Since $\log\rho_{\rm nat}$ depends only on physical fields, its self-bracket, flat BV Laplacian and translation-ghost derivative vanish. Thus for $0\le j\le3$,
$$
 [g^j]\left\{\tfrac12(S_{\rm BV},S_{\rm BV})-\hbar\Delta_{\rho_{\rm nat}}S_{\rm BV}
        -2(\epsilon\sigma^\mu\bar\epsilon)\partial_{\xi^\mu}S_{\rm BV}\right\}=0.
$$
In this form the ghost-free and antifield-free coefficients of $S_{\rm BV}$ are those of the original physical action itself.

## 8. A sixth-degree test on constant links

Keep the Gaussian and first-order field changes of §7. Consider further order-$g^2$ changes of the constant fields that preserve the already matched Yukawa coefficient at order $g^3$. A necessary and sufficient test for removing a purely bosonic sextic discrepancy by the *bosonic part* of such a change uses three constant link configurations. This test concerns the classical physical boundary.

Let $A$ be the matrix with the four Pauli coefficient rows of the constant link logarithms, $Q=A^TA$ their color Gram matrix, and $T=\operatorname{tr}Q$. The quartic potential per cell is $V=[T^2-\operatorname{tr}(Q^2)]/4$. For a row $A_\mu$ put $x_\mu=A_\mu A_\mu^T$. The candidate sextic $P$ is invariant under signed axis permutations and simultaneous color rotations and vanishes on parallel rows. Use the three row changes
$$
         F_\mu=x_\mu A_\mu,\qquad F_\mu=T A_\mu,\qquad F_\mu=A_\mu Q
         \qquad(\text{first expression at fixed }\mu).
$$
These span all equivariant cubic row changes. The multiplicities of the axis labels must be either three copies of $\mu$, or one $\mu$ and two copies of another axis. Pairing the four color slots gives exactly the displayed three maps. At degree six, color scalars are products of three row pairings. The invariant tensors of the orthogonal group are generated by pairings, and at this even degree a color reflection equals a rotation times simultaneous reversal of every color vector. For axis multiplicities $6$, $4+2$, $2+2+2$ there are respectively one, two, and three distinct pairings after axis permutations. For parallel rows all pairings in a given partition coincide. The three resulting symmetric monomials in squared row lengths are independent. Hence the subspace vanishing on parallel rows has dimension at most three.

Write $e_1,e_2,e_3$ for the three coordinate rows of the orthonormal Pauli frame. The columns in the matrix below are the three differentials $\mathrm dV[F]$ in the displayed order. They follow by contracting $TA-AQ$ with the row variation. Evaluate $P$ on the same three arrays and denote its values by $P_1,P_2,P_3$ in row order:
$$
 \begin{array}{c|rrr}
 (e_1,e_2,0,0)&2&4&2\\
 (e_1,e_2,e_3,0)&6&18&6\\
 (e_1,e_1,e_2,e_3)&10&40&14
 \end{array}
 \qquad
 \det\begin{pmatrix}2&4&2\\6&18&6\\10&40&14\end{pmatrix}=48 .
$$
The three differentials belong to the specified subspace and form a basis. In $P$ the coefficient of the first differential is $(P_1+2P_2-P_3)/4$.

The leading constant gluino Pfaffian divided by its fixed spin pairing is $4\det Q$. If $F$ can be compensated in the Yukawa form by a quadratic linear change of the gluino, its derivative of $\det Q$ must be a quadratic scalar times $\det Q$, by differentiating the Pfaffian congruence. Averaging the change over signed axes and color rotations makes the scalar a multiple of $T$. On the two full-rank arrays in the table, $\mathrm d(\det Q)[F]/(T\det Q)$ for $F_\mu=x_\mu A_\mu$ equals $2$ and $3/2$. For $TA$ and $AQ$ the respective ratios are identically $6$ and $2$. Thus the first change has coefficient zero. The other two admit explicit compensations. For $F=TA$ change the gluino by $-T\chi_0/2$. For $F=AQ$ apply $Q-T\mathbf1/2$ to each gluino color column. Indeed for any color matrix $B$ and Pauli color column $v$,
$$
 B^T\operatorname{ad}(v)+\operatorname{ad}(v)B
       =\operatorname{ad}\big((\operatorname{tr}B\,\mathbf1-B)v\big),
$$
by the alternating color volume form. This proves that the scalar test for the stated relative matching problem is
$$
                             P_1+2P_2-P_3=0 .
$$
Keeping the already matched density at order $g^2$ further restricts this relative field change. The even divergence of $TA$ in twelve coordinates is $14T$. For $AQ$, differentiating $Q=A^TA$ in the four rows gives $8T$ for the even divergence: the direct term is $4T$, and differentiating the two factors of $Q$ gives $T+3T$. The odd contribution is minus the trace of the gluino change, equal to $6T$ or $2T$, respectively. Any additional linear gluino change preserving the Yukawa form has zero trace on full-rank $A$ by its Pfaffian, hence polynomially everywhere. Consequently the two total divergences on constant bosonic data are $20T$ and $10T$.

This restriction persists if the relative field change includes nonconstant modes and preserves the already matched physical Gaussian coefficient at order $g^2$. At $z=0$ its linear normal block at bosonic constant data must be infinitesimally orthogonal for the symmetric Hessian and infinitesimally symplectic for the skew Hessian. Indeed the order-$g^2$ variation of $S_2$ is zero for all $z$. Both infinitesimal traces vanish. Terms of higher nonconstant degree do not contribute to the divergence at $z=0$. Thus on this locus the allowable sextic shifts preserving the preceding density reduce to the line
$$
   \mathrm dV[TA-2AQ]=6\det Q .
$$
Here $\mathrm dV[TA]=4TV$ and $\mathrm dV[AQ]=T\operatorname{tr}(Q^2)-\operatorname{tr}(Q^3)=2TV-3\det Q$. In particular the stronger three-array test in this class is $P_1=0$ and $P_3=2P_2$. The displayed field change and its accompanying gluino change realize every multiple on this line on the constant bosonic locus. The other sixth-degree coefficients and the unrestricted quantum master equation remain open. [Constant Pfaffian and normalization](zero_mode_quantum.md#1-the-pfaffian-and-the-partition-function) · [Constant gluino at fifth degree](quartic_compatibility.md#9-fifth-field-order-on-constant-links-and-gluinos)

**The anisotropic coefficient for the native action.** On the uniform links $\exp(tA_\mu)$ use the translation-equivariant vacuum polar frame for Craig's connection. Its coefficients have unit cell period. At first order the curvature is zero, and the period integrals of the connection coefficient give $A_\mu$ by linearity and the one-direction flat holonomies. A periodic gauge transformation with mean-zero infinitesimal parameter removes its exact part. The quadratic curvature is $[A_\mu,A_\nu]$ pointwise by the reconstruction calculation. The quadratic connection coefficient is therefore closed. Its harmonic part vanishes: simultaneous inversion reverses a constant one-form and fixes a polynomial quadratic in the input rows. Use the mean-zero primitive again. These choices are equivariant because the cell Laplacian commutes with axis and color symmetries. The resulting potential begins with $tA+t^3 b_3(y)$ through third order. [Pointwise reconstructed curvature](constant_quartic.md#1-craigs-connection-to-second-order)

In the cubic coefficient of the covariant codifferential of this curvature, the spatially varying term is $\mathrm d^*\mathrm d b_3$. The other term is a bracket of $A$ with its constant commutator curvature. At lower orders the codifferential is zero, so only the flat multiplier $K$ of the gauge action contributes to the cubic shift of the connection. It has $K(0)=0$ and $K(k)=1/|k|^2$ at every nonzero cell frequency $k\in2\pi\mathbb Z^4$. On those frequencies $\mathrm d^*\mathrm d$ has symbol $|k|^2\mathbf1-kk^T$. Thus the shifted cubic connection has only a longitudinal component on nonzero cell frequencies. Its curl is zero and its mean is the cell mean of $b_3$. At order six in the curvature square, the product of the quadratic curvature with an exterior derivative of the fourth-order periodic connection integrates to zero. What remains per cell is precisely $\mathrm dV[\int_{\rm cell}b_3]$. On constant colors the plaquette convolution has zero constant and linear coefficients: the first moments of its even displacement kernel vanish. The signed plaquettes start at $t^2$, and their squared convolved norm starts at $t^8$. [Gauge filter and its values at the images](gauge_block.md#2-a-filter-which-preserves-the-transverse-mass-shell) · [Constant covariant convolution](plaquette_rotations.md#1-constant-links)

For parallel rows, their color stabilizer keeps the connection and both chosen gauge parameters in the same Abelian subalgebra. The reconstructed flat connection has the specified holonomies at every small $t$, so its harmonic part is exactly $tA$. Thus the equivariant cubic $\int_{\rm cell}b_3$ vanishes on parallel rows; among the three row changes it is a multiple of $AQ-TA$.

The constant field substitution $f_3$ of §4 also has zero coefficient of $x_\mu A_\mu$. On a charged color line for parallel rows, $p$ is the vector of small adjoint link phases. The dressed inverse Dirac kernel is the sum over images with its $1/2$ contact removed. Its physical image is $(\mathrm i\not p)^{-1}$ times the squared smooth sampling weight. The quadratic Taylor polynomial of that weight is $1-c|p|^2$ for a real constant $c$, by axis reflections and permutations. At every other image at least one cubed sinc vanishes to order three; smooth decay gives an image-sum remainder bounded by $C|p|^6$. Inverting therefore gives a cubic correction proportional to $|p|^2\mathrm i\not p$. The $d(A)^3$ term in §4 has the same form on the charged line. For arbitrary parallel rows this excludes a contribution proportional to the **individual** cubed phase $p_\mu^3$. The remaining constant density change at order $g^2$ has bosonic coefficient a quadratic invariant times $A$, hence a multiple of $TA$. The physical field substitutions may be chosen axis equivariant: the midpoint frames, smaller-angle rotation, Hessian and graded differentiation used above all intertwine signed permutations on the physical sector.

It follows that the native sixth-degree discrepancy obeys $P_1+2P_2-P_3=0$. For relative physical field substitutions that also preserve the preceding density, the outstanding scalar test on this bosonic sector reduces to $P_1=0$, evaluated at $(e_1,e_2,0,0)$. The cancellation of the anisotropic coefficient uses the actual filter on every reciprocal image; independence of the three array evaluations alone would leave it undetermined.

## 9. The rank-two coefficient from the native flat determinant

Use per-cell normalization and take $P$ to be native minus pulled-back tree action at order $g^4$ on constant bosonic fields. The $r$ below is the real analytic logarithm of the flat one-color Majorana factor times the gauge-orbit Jacobian divided by the transverse gauge Gaussian determinant, in the [native determinant calculation, §§2–3](flat_mass_correlation.md#2-the-orbit-volume-and-the-fourier-factors). Its Fourier coefficient at integer frequency $n$ is $\widehat r(n)$ with the normalization of that calculation. Then at every fixed odd $N\ge3$ the scalar test of §8 has value
$$
 P_1=\frac{N^6}{5}\sum_{\substack{m\in\mathbb Z^4\setminus\{0\}\\\mathrm{winding\ vectors}}}
                            m_1^2\,\widehat r(Nm),\qquad
 |P_1|\le C e^{-\kappa N}
$$
for some $C,\kappa>0$ independent of $N$. The first axis can be any of the four lattice axes. The formula evaluates the coefficient without a sign or a vanishing assumption.

**A choice of the constant field map.** In the periodic frame of §8, the reconstructed fine connection through geometric order three is $tA+t^3 b_3(y)$. Here $t$ scales the constant physical input, and equals $g$ when reconstructing the link $\exp(gA)$. On the unit cell restrict to zero *lattice* momentum. The continuum fluctuations in that sector still have all reciprocal-image frequencies. Split its fine Dirac operator into constants and their orthogonal complement. The constant block is
$$
                  t\,d(A)+t^3 d\!\left(\int_{\rm cell} b_3\right)
$$
through this order. The off-diagonal blocks start at $t^3$ because $tA$ has constant coefficients. The complementary inverse is bounded near $t=0$ by the nonzero cell Fourier gap. Write $B_{00}(t)$ for the smooth site average acting on fine constant spinors in this frame. It is the identity at zero. Its first derivative vanishes: $B_{00}$ is a color map acting trivially on spin, and simultaneous inversion reverses $A$ while fixing the mean and the sampling site. The restriction of $B(0)$ to the orthogonal complement vanishes by the partition of unity of the cell weights. Its perturbed restriction therefore starts at $t$.

For an array with invertible $d(A)$, first remove the $1/2$ contact from the site covariance as in §4. The dressed constant Dirac kernel is $(B\not D_f^{-1}B^\dagger)^{-1}$, with $\not D_f$ the fine covariant Dirac operator. Gaussian block elimination in the preceding splitting corrects the constant fine kinetic block first at $t^6$. It corrects the external row $B_{00}$ first at $t^4$, by the product of the complementary sampling row, complementary propagator and off-diagonal kinetic block. The remaining direct complementary covariance starts at $t^2$. Inverting adds one factor of the order-$t$ effective kinetic operator on either side of that covariance, so it first affects the dressed kernel at $t^4$. Consequently,
$$
 [t^j]\left\{D(1-D/2)^{-1}
   -B_{00}^{-\dagger}
       \left[t\,d(A)+t^3 d\!\left(\int_{\rm cell} b_3\right)\right] B_{00}^{-1}
     \right\}=0,\qquad 0\le j\le3 .
$$
Both sides are Taylor-polynomial identities in the entries of $A$. They extend to singular arrays from the open set of full color rank, where the [constant Pfaffian](zero_mode_quantum.md#1-the-pfaffian-and-the-partition-function) is nonzero.

Choose the constant physical substitutions
$$
 A\longmapsto A+g^2\int_{\rm cell} b_3,\qquad
 \chi_0\longmapsto B_{00}(g)^{-1}(1-D(gA)/2)^{1/2}\chi_0 .
$$
The first substitution reproduces the complete native bosonic sextic by §8. The second gives the native constant gluino bilinear through $g^3$, with its physical spin pairing, since $B_{00}$ is real on the color space and commutes with $C$. At first order these are exactly the dressed map of §4. Extend on nonconstant modes using §7 to match their tree coefficients through $g^3$. At bosonic rank-one data $A_\mu=a_\mu T_3$, the constant connection substitution fixes all four holonomy coordinates and the directions from global conjugation. The adjoint neutral line has trivial parallel transport. On its four spinors $B_{00}$ and the square-root dressing are the identity and $D$ vanishes. Translations forbid linear mixing of the nonconstant and constant sectors at these data.

**The physical density at commuting fields.** Compare the Gaussian normal factors on the regular commuting locus after saturating the four neutral gluinos by the physical opposite-chirality site masses of the [flat determinant calculation](flat_mass_correlation.md#1-the-four-source-integral-on-the-regular-flat-locus). Constant site profiles suffice. The factors due to the two mass insertions, the four neutral-mode norms and the Weyl identification are independent of $a$. The heat factor is retained. From the two triangular decompositions of the Dirac Gaussian, saturation of the prime is equivalently performed on the four site spinors; a common positive mass gives unit derivative on these parallel modes. For each regular holonomy this is an identity between densities of orbit and Gaussian determinants at that background. No interchange between a saddle integral and a singular-holonomy limit is used. [Native source and its contact](fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino)

In the split reference of §7 the nonconstant normal factor is independent of $a$. Compare two nonzero rank-one data $a,a_*$ at the same $g$. The two global color-orbit directions, six charged transverse bosons and eight charged gluinos give, in order, the following exact relative product:
$$
       \left(\frac{|a|}{|a_*|}\right)^2
       \left(\frac{|a|}{|a_*|}\right)^{-6}
       \left(\frac{|a|}{|a_*|}\right)^4=1 .
$$
Indeed the two orbit tangents scale with $|a|$, the eigenvalue of the charged transverse Hessian is $g^2|a|^2$ in the same volume metric, and the charged Clifford singular value is $g|a|$. The changes of physical fields pull back both normal factors with their Berezinians. On the commuting locus their tangent action on the holonomies, the color-orbit directions and the neutral gluinos is the identity. In particular they preserve the two insertions restricted to the neutral kernel. This also follows from the block change-of-variables formula for the Hessian at a stationary field. The term with the second derivative of the field map is multiplied by the vanishing physical gradient.

Before the order-two density correction, the native and reference Hessians already agree to the accuracy needed for their relative $g^2$ coefficient. At each fixed nonzero $a$, the nonconstant Hessians are invertible at order zero and agree through $g^2$. The constant charged Dirac block starts at $g$ and agrees through $g^3$. The six constant transverse gauge Hessians start at $g^2$ and agree through $g^4$ by the sextic tree comparison. Thus the only difference in the $g^2$ coefficient of the logarithms of the normal densities is the correction $b$ of §7 at $(A,0)$. In the slice expression the original gauge-orbit factor includes both the mean-zero Jacobian and these two constant orbit directions. Dividing by the same group volume cancels their coordinate conventions. For the native measure the ratio at $a,a_*$ is $P_N(Ng\,a)/P_N(Ng\,a_*)$ by the [flat holonomy identity](flat_mass_correlation.md#3-cancellation-at-zero-momentum), since the four adjoint holonomy angles are $Ng\,a$. Field-independent terms cancel, and the homogeneous quadratic coefficient at $a_*=0$ follows by continuity. This gives
$$
\begin{aligned}
 b(A,0)
 &= [g^2]\log\frac{P_N(Ng\,a)}{P_N(0)}\\
 &=-N^6\sum_{\substack{m\in\mathbb Z^4\setminus\{0\}\\\mathrm{winding\ vectors}}}
                         \widehat r(Nm)(m\cdot a)^2 .
\end{aligned}
$$
The two charged colors supply $2\cos(m\cdot\alpha)-2$ in the logarithm. Axis symmetry makes this quadratic form a multiple of $|a|^2$. For **all** constant bosonic arrays $b(A,0)$ is a multiple of $T$ by signed-axis and color invariance. Denote its multiplier by $C_N$. Differentiating the original finite grid product before expanding it in windings gives the alternative exact expression
$$
 C_N=\sum_{\substack{k\in(2\pi/N)\{0,\ldots,N-1\}^4\\\mathrm{lattice\ momenta}}}
             \partial_{k_1}^2 r(k)=-5P_1 .
$$

On bosonic constant data the time-$g^2$ density flow of §7 is $g^2 b(A,0)Y/20$ to first order in that flow. It adds $4 b(A,0)V/20$ to the per-cell sextic of the reference, since $YV=4V$. The native-minus-reference sextic for this choice is $-b(A,0)V/5$. At $(e_1,e_2,0,0)$ one has $T=2$, $V=1/2$, yielding the claimed $P_1$. Relative to the §7 choice, the two physical maps first differ at $g^2$ and both preserve the matched lower physical action and density. By §8 their sextics can differ on constant bosonic data by a multiple of $\det Q$, zero at this rank-two point. The rank-two formula therefore applies to both.

Finally $|\widehat r(n)|\le C_0 e^{-c_0|n|_1}$ follows from the analytic flat determinant in a fixed strip. For $N\ge3$ the sum with $m_1^2$ is bounded by a constant times $e^{-c_0N/2}$. The factor $N^6$ is absorbed by decreasing the exponent once more. This gives a cutoff-uniform estimate on this coefficient of the physical constant sector. Exact equality to zero at a particular $N$ requires the displayed winding sum to vanish. Estimates on nonconstant interacting modes and the other physical source coefficients are further requirements.

## 10. The full fourth-order rigid-ghost defect

There is a choice of antifield terms with the original physical action and density through $g^4$ for which the entire coefficient of the rigid QME at this order is
$$
 -\frac{N^4 C_N}{5}\,d(TV).
$$
Here $d$ is the Gaussian rigid differential from §7, acting on the constant fields in the site-mean normalization. The coefficients at orders zero through three still vanish. Each polynomial coefficient of the displayed defect in the twelve mean link components, the twelve mean gluinos and the rigid ghosts is bounded by $C e^{-\kappa N}$ with constants independent of the odd period. The antifield maps used to obtain it are defined separately at each period.

First retain the next fermionic tree order in the preferred constant map of §9. Its contact-subtracted native kernel anticommutes with $\gamma_5$. By simultaneous axis inversion at a site it is odd as a function of $t$ for uniform links. The mean sampling block $B_{00}(t)$ is even in the same equivariant periodic frame. The comparison in §9 is therefore odd on both sides, and the equality extends to $j=4$. Undoing the same square-root dressing preserves that order of agreement. The bosonic map matches the constant sextic by §8. At this stage the native tree action on the constants agrees through $g^4$, including arbitrary constant gluinos.

In the split physical variables the only terms are the nonconstant Gaussian, $g$ times the constant Yukawa and $N^4 g^2 V$. The transformations restoring the first-order BV vertex in §7 induce an ordinary field diffeomorphism on the physical boundary. The pure gauge shear and the generator vanishing with the rigid ghosts act identically there. The physical cubic primitive induces a field flow with zero divergence. Subsequent physical cotangent lifts give a physical action equal to the split action composed with a field map $\Psi$ and a density equal to its Berezinian, up to a common constant. Arrange the tree matching on the nonconstant fields through $g^3$ before correcting the density. To compose a further physical field map on the split side, conjugate it by $\Psi$ and use its quantum cotangent lift on the full master action. This keeps all antifield and rigid-ghost terms in the QME.

Apply the order-two correction of §7 in these split coordinates, expressing $b$ in the corresponding linear frame. On the constants its pure bosonic part is $C_N T$. Its pure fermionic part at this degree has two gluinos. Simultaneous inversion acts there by $\gamma_5$, so a term containing one gluino of each chirality is odd and vanishes. Write $b_+,b_-$ for the two same-chirality pieces on the constants. The even field vector $R$ with $R\chi_0=\gamma_5\chi_0$, zero on all other variables, obeys
$$
 \operatorname{div}R=-3\operatorname{tr}_{\rm spin}\gamma_5=0,\qquad
 Rb_\pm=\pm2b_\pm,\qquad R V=0,\qquad R(\chi_0^TCd(A_0)\chi_0)=0 .
$$
The last identity follows from $\gamma_5^T C=C\gamma_5$ and $\{\gamma_5,d(A_0)\}=0$. Thus $(b_+-b_-)R/2$ supplies the complete pure-fermion divergence at order two while preserving the constant action. For the remaining monomials use $b_{p,q}Y/(18+p-q/2)$ from §7. Every such vector annihilates the split Gaussian and the Yukawa. Its order-two flow can first change the split tree action at $g^4$ through $YV=4V$. On the constant fields only the bosonic vector $C_NTY/20$ contributes there. At order three apply the same divergence inverse using $Y$. This next flow can change the split tree action only from $g^5$ onward.

At order four subtract the tree residual on constant fields from the complete residual. Every remaining monomial contains at least two nonconstant legs by integer translation. The correction $H^{-1}\mathrm d_z V_r/r$ of §4 removes these monomials; its induced change in the logarithmic density is included before fixing the order-four density by the divergence inverse in §7. That final flow leaves the order-four tree coefficient intact. The resulting transported master action satisfies the exact coefficient identities through $g^4$. Its ghost-free and antifield-free order-four excess over the native action is $N^4 C_NTV/5$, with the physical density now matched. Subtract $g^4 N^4 C_NTV/5$ from this action to restore the original physical boundary. Both the flat and physical-density BV Laplacians annihilate this correction, and it is independent of $\xi$. The order-four QME changes by its free differential alone, giving exactly the displayed defect. In the per-cell Pauli pairing its polynomial is determined by
$$
 d(TV)=\langle 2VA_0+T(TA_0-A_0Q),\,dA_0\rangle .
$$
Here $Q=A_0^TA_0$ and $\langle X,Z\rangle=\operatorname{tr}(X^TZ)$ on the four Pauli rows. On mean links $dA_0$ is the free supersymmetry variation linear in the mean gluino and a rigid ghost. Its translation term vanishes. For real bosonic rows, $0\le Q\le T\mathbf1$, $0\le V\le T^2/4$ and $\|A_0\|_{\rm F}=\sqrt T$ in the Frobenius norm. Hence
$$
                 \|2VA_0+TA_0(T\mathbf1-Q)\|_{\rm F}
                 \le \tfrac32 T^{5/2}.
$$
The extra $N^4$ in the full action is absorbed into the exponential bound from §9. This estimate is for the coefficient of the master equation in the identity chart. Summability of the higher orders, local supercurrents on the compact field space and the limiting physical correlations remain open.

## 11. A relative fourth-order obstruction for the rigid supersymmetry QME

Fix the identity chart of the periodic four-corner regulator at odd $N\ge3$. Fix the **complete** coefficients $W^{(0)},W^{(1)},W^{(2)},W^{(3)}$ in the construction of §10 of the rigid SUSY calculation, including their antifield, residual conjugation-ghost, translation-ghost and quantum terms. Allow an arbitrary ghost-number-zero coefficient $W^{(4)}$ regular in the fields, antifields and ghosts at the origin and formal in nonnegative powers of $\hbar$. Its physical boundary at zero ghosts and antifields is the prescribed order-four coefficient of the native action minus $\hbar\log\rho_{\rm nat}$, up to a field-independent normalization. The rigid ghosts and their differential are those of §2.

**Proposition.** A choice of $W^{(4)}$ with this boundary satisfies the full rigid QME through $g^4$ if and only if $C_N=0$, where $C_N$ is the constant-density coefficient of §9. In its flat determinant notation,

$$
C_N=\sum_{\substack{k\in(2\pi/N)\{0,\ldots,N-1\}^4\\
                       \mathrm{lattice\ momenta}}}\partial_{k_1}^2 r(k).
$$

**Proof.** For the fourth coefficient constructed in §10, the complete QME defect is

$$
-\frac{N^4 C_N}{5}\,d(TV),\qquad
d=(W^{(0)},\,\cdot\,)-2(\epsilon\sigma^\mu\bar\epsilon)\partial_{\xi^\mu}.
$$

Here the four Pauli rows of the constant link logarithms form $A_0$, $Q=A_0^TA_0$, $T=\operatorname{tr}Q$ and $V=[T^2-\operatorname{tr}(Q^2)]/4$ per cell. For all constant rows and mean gluinos $\chi_0$, the component in the mean fields is explicitly

$$
d(TV)=\operatorname{tr}\!\left[
  \bigl(2VA_0+T(TA_0-A_0Q)\bigr)^T\,dA_0
\right].
$$

If $C_N=0$, the constructed coefficient satisfies the equation at every antifield, ghost and quantum degree.

Change this coefficient by $D$, keeping all four lower coefficients fixed. The complete change in the $g^4$ equation is $(d-\hbar\Delta)D$. Remove the field-independent boundary constant of $D$. Take the tree coefficient, put the nonconstant physical variables $z$, all antifields, $c_0$ and $\xi$ equal to zero, and retain total degree one in the two commuting Weyl ghosts $\epsilon,\bar\epsilon$. In this projection $(d-\hbar\Delta)D$ vanishes. Indeed:

1. The tree Laplacian contribution vanishes because $D$ contains no negative powers of $\hbar$. At zero ghosts and antifields the Gaussian physical equations on the nonconstant fields are their Hessian applied to $z$, and the Gaussian physical action is independent of the mean fields. The term obtained by differentiating $D$ in a physical antifield thus has zero ghost-independent coefficient on the stated locus. At one rigid ghost, differentiating $W^{(0)}$ in a physical field introduces an antifield in the variation term, which is also zero on this locus.
2. The remaining physical-field derivative of $D$ can multiply a free one-rigid-ghost variation only through the ghost-free, antifield-free tree boundary of $D$. That boundary vanishes identically for all physical fields, hence so do all its physical derivatives. The Gaussian action has no physical variation of ghost degree zero on the locus.
3. At free order the gauge variation $\partial c_0$ of a constant ghost is zero, and the Gaussian physical variations are independent of $c_0$. The derivative of the Gaussian master action in $c_0$ therefore contributes nothing there. Its variation of $c_0$ is $-2\mathrm i(\epsilon\sigma^\mu\bar\epsilon)(A_0)_\mu$ on the locus. The variation of $\xi^\mu$ is $-2\epsilon\sigma^\mu\bar\epsilon$. Both have rigid-ghost degree two; the variations of the commuting Weyl ghosts vanish. The physical translation term is proportional to $\xi^\mu$ and the derivative of a constant field is zero. These statements also account for the quadratic gluino-antifield closure term, whose differentiated contributions retain an antifield or at least two rigid ghosts.

Thus every admissible completion has the same projected tree defect. To test it take $A_0=(e_1,e_2,0,0)$, with $e_1,e_2$ the first two orthonormal Pauli rows. Then $Q=\operatorname{diag}(1,1,0)$, $T=2$, $V=1/2$ and $A_0Q=A_0$. The gradient in the displayed trace is $3A_0$. In the complexified MPW Weyl frame the free mean-link variation of color $i$ is

$$
(dA_0)_\mu^{\,i}
=\epsilon^a(\sigma_\mu)_{a\dot b}\bar\lambda^{i\dot b}
+\lambda^{ia}(\sigma_\mu)_{a\dot b}\bar\epsilon^{\dot b},
$$

where $\lambda,\bar\lambda$ are the Weyl components of the mean gluino. Put $\bar\epsilon=0$, select the coefficient of the first component of $\epsilon$, and use only the color-one dotted gluino. In the chosen Weyl frame set that dotted column to $\sigma_1^{-1}(\vartheta,0)^T$ for a single odd generator $\vartheta$; all other gluino components vanish. The Euclidean spatial Weyl matrix $\sigma_1$ is invertible. The selected coefficient of $(dA_0)_1^{\,1}$ is exactly $\vartheta$, and $(dA_0)_2^{\,2}=0$. The projected defect on this test is therefore

$$
-\frac{3N^4 C_N}{5}\,\vartheta.
$$

Its vanishing requires $C_N=0$, proving necessity. For a formal germ one may put a scalar parameter times the displayed rank-two array and extract its fifth power, giving the same coefficient without evaluation away from the origin.

The criterion fixes the complete lower master action and the physical fourth-order boundary. Section 9 proves an exponential bound on $C_N$ and leaves its exact vanishing at a given period undetermined. [Native rigid QME, §§2, 7, 9–10](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee/n1/rigid_susy_qme.md) · [Maggiore–Piguet–Wolf, §2](https://arxiv.org/abs/hep-th/9507045)
