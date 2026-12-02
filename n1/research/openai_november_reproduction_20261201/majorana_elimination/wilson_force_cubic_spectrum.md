# The surviving Wilson scalar in the supersymmetry Ward force

Li Botao, human operator. OpenAI Codex. [Issue 107][issue], Wilson–Majorana route, input [ead85b34][input]. Use the original once-improved Ward decomposition of the four-leaf divergence. Its centered Wilson gauge force is the term $M_\nu G_\nu$ in [the joined force identity][joined]. The holonomy commutator and higher-difference terms of that identity are separate insertions. Here the external spinor is the original $\gamma_\nu\lambda(x)$ contracted with $M_\nu G_\nu(x)$ and summed over all four directions. Call this specific gauge-force spinor $\mathcal G(x)$ in the equations below. The color basis for the link variation is precisely $t^A=i\sigma_A/2$, so $G_\nu^A=-(4/\beta)\mathscr D^A_{x,\nu}S_g$. Use the original right insertion $\overline{\mathcal G}=\mathcal G^TC$, retaining the order of its Grassmann factors.

At zero bare mass, with $g_N^2=4/\beta=1/\log N$, $3\mid N$, the unrestricted signed law obeys
$$
 \lim_{R\to\infty} R^{11}\lim_{N\to\infty}
      \beta^2\langle\mathcal G(R\hat0)\overline{\mathcal G}(0)\rangle
       =\frac{252}{\pi^6}\gamma_0.                                       \tag{1}
$$
Writing the physical-time spin projection as
$H_N(d)=\beta^2\operatorname{tr}[\gamma_0\langle\mathcal G(d\hat0)\overline{\mathcal G}(0)\rangle]/4$,
one has
$$
 \lim_{3\mid N,\ N\to\infty}\frac{\log H_N(N/3)}{N}=0.                 \tag{2}
$$
The proof keeps the derivative on a specific gluino and retains the charged link normalization from the [complete matter-source elimination](transported_hopping_current.md).

## Gather the two link endpoints before taking a limit

Let $X=\lambda(x)$ and $Y_\pm$ be $\lambda(x\pm\hat\nu)$ parallel transported to $x$ along that bond in the adjoint representation, including the antiperiodic sign on each crossing. Use the source's color-antisymmetric trilinears $T_\nu(A,B,P)$ and $T_{\nu,*}(A,B,P)$. Their bilinear matrices are $C\gamma_\nu$ and $C$ respectively, and the remaining pin is $\gamma_\nu P$. In a color basis each contraction uses $\epsilon_{ABC}$ on the pin, left and right gluino colors in that order. $T_\nu$ is symmetric in its first two arguments, $T_{\nu,*}$ antisymmetric, by Grassmann interchange and $C^T=-C$. [Exact force and endpoint Fierz identity][fierz]

The fermion action is $\lambda^T C D_m\lambda/2$. Differentiating the forward Wilson hop $-(r-\gamma_\nu)\operatorname{Ad}(U_\nu)/2$ with the stated basis and including its reverse gives one half of the source's vector bilinear minus $r/2$ times its scalar bilinear; the original Wilson parameter is $r=1$. The spatial or temporal site average $M_\nu$ gives equal halves from the two adjacent tails. In the common frame their ordered row pairs are $(X,Y_+)$ and $(Y_-,X)$ with the pin at $x$ in each. The four-dimensional on-site sum $\sum_{\nu\,{\rm axes}}T_\nu(X,X,X)=0$ is the original Fierz identity. Consequently the exact cubic after gathering at this site is
$$
 Q(x)=\sum_{\nu\,{\rm axes}}\left[
 T_\nu\!\left(X,\frac{Y_++Y_--2X}{2},X\right)
 -r\,T_{\nu,*}\!\left(X,\frac{Y_+-Y_-}{2},X\right)\right].              \tag{3}
$$
The literal site-averaged derivative of $S_f$ times its pin is $Q/2$. This regrouping also applies under a nonconstant site test: each of the two terms multiplying its value at $x$ has already been collected at $x$. It keeps the signed neighbor on temporal bonds. In the Haar identity $\mathcal G$ inserts $2Q/\beta$ when all other sources are independent of the differentiated links. The derivative of the incoming pin's transport vanishes after the differentiated generator is contracted with its own color slot. Twice applying the identity on disjoint supports gives
$$
 \beta^2\langle\mathcal G(x)\overline{\mathcal G}(y)\rangle
       =4\langle Q(x)\overline Q(y)\rangle .                              \tag{4}
$$
Fixed large $R$ and the asymptotic physical clock have disjoint stencils. Contact terms must be retained when other marked observables depend on the differentiated links. [Haar substitution and the incoming pin][joined]

## Six Wick contractions

The [signed microscopic theorem][joint] gives the free Wilson–Majorana Pfaffian on every fixed finite set of dressed rows in (3). The exceptional minors are included. The color-diagonal free covariance pairs equal colors, so each of the three color lines joins the two different insertions. The same-color statement is made after the fixed-offset limit.

With the free contraction $G C^{-1}$, write $S(z)=\gamma\cdot z/(2\pi^2|z|^4)$ for the leading homogeneous part of $G(z)$. The vector term in (3) gives a second derivative of this kernel. The scalar term gives a first derivative. More explicitly, the vector term has Fourier multiplier $\cos k_\nu-1$, and the scalar term $i\sin k_\nu$ on the middle gluino. The residual symbol after removing $-i\gamma\cdot k/|k|^2$ has derivatives of order $j$ bounded by $C_j|k|^{-j}$ near zero. Multiplication by $s$ difference factors of total vanishing order $s$ improves the remainder bound at time distance $R$ to $C_s R^{-4-s}$ by dyadic Fourier integration by parts. Cross terms with a vector insertion are $O(R^{-12})$ and vector–vector terms are $O(R^{-13})$. Here the bounds concern the infinite lattice limit of these kernels.

For the scalar term the leading vertex in (3) is
$-r\,\epsilon_{ABC}(\lambda_B^T C\,\partial_\nu\lambda_C)\gamma_\nu\lambda_A$ summed over axes. At $z=\hat0$ remove the common factor $(2\pi^2)^{-1}$ from the three continuum kernels. Their derivative matrices are
$$
 \gamma_0,\qquad \gamma_\nu-4\delta_{\nu0}\gamma_0,\qquad
 -4\big(\delta_{\rho0}\gamma_\nu+\delta_{\nu0}\gamma_\rho+
                  \delta_{\nu\rho}\gamma_0\big)
                +24\delta_{\rho0}\delta_{\nu0}\gamma_0 .
$$
Use the second derivative on one line if the two differentiated colors are the same and the two first derivatives on distinct lines otherwise. A derivative in the right coordinate contributes a minus. Ordering the three fields at each end by color cancels its $\epsilon_{ABC}$ permutation sign. Three cross-pairs in this order contribute a further minus. Contract the resulting kernels with the two $C$ and the two pin $\gamma$ matrices and multiply by the final right $C$. The coefficient for each ordered pair of derivative directions is proportional to $\gamma_0$. With the axes ordered $0,1,2,3$ the scalar multipliers before restoring $r^2/(2\pi^2)^3$ are
$$
 \begin{pmatrix}
 90&6&6&6\\
 6&162&-18&-18\\
 6&-18&162&-18\\
 6&-18&-18&162
 \end{pmatrix}.
$$
Their sum is $504$. This gives $63r^2\gamma_0/\pi^6$ for $Q$, and (4) gives (1). The same microscopic argument at a fixed disjoint lag against a single original clover–gluino probe gives zero after stripping the factors $2/\beta$ and $g_N$. Any free pairing with one external gluino would leave a same-vertex color contraction at the cubic vertex.

The surviving scalar vertex cannot be written solely as a local free equation of motion and a translation-invariant total derivative. In the source Weyl basis take left spinors $u_1=(1,0)^T$, $u_2=(0,1)^T$, $u_3=(-1,-1)^T$. Fix complex momenta by their right-from-left Weyl matrices
$$
 p_{C,0}I+i \boldsymbol p_C\cdot\boldsymbol\sigma=(1,0)^T(u_{C,2},-u_{C,1}).
$$
Here $C$ labels the three colors and the right side is an outer product; the spatial vector and Pauli matrices on the left are contracted in the supplied Euclidean basis. Each matrix is null and kills $u_C$, and their sum is zero. For the three fields with those left spinors, independent odd amplitudes and factors $\exp(p_C\cdot x)$, the scalar vertex without its factor $-r$ has right components $(6,0)^T$ times the ordered product of the three amplitudes. Each of the six color assignments contributes the first unit component. Every total derivative on those three modes vanishes since their momenta sum to zero. This is an algebraic test of the proposed free-field identity.

## The physical clock

Time reflection sends $Y_+\leftrightarrow Y_-$ on temporal links and preserves their order on spatial links. In the source Euclidean Weyl frame put $H=-C\gamma_0$ for the spin reflection matrix and let $s_0=-1$, $s_j=1$ for spatial $j$. It obeys $H^T\overline C H=-C$ and $\overline{\gamma_\nu}H=s_\nu H\gamma_\nu$. The anti-automorphism reverses three odd factors. The centered first difference gives a factor $s_\nu$, and the centered second difference is reflection even. In the vector term its second $\gamma_\nu$ instead gives the other $s_\nu$. Thus both terms of (3) have the same time-reflection law as the elementary gluino.

Enclose the three time slices of (3) in a fixed-width slab. Coherent transfer puts the slab insertion and its adjoint on the two respective arcs, with the physical Gauss projection and the ordinary thermal trace. In the spin projection of (2) this gives a sum of nonnegative weights times $\lambda_i^{N-d-w}\lambda_j^{d-w}$, where $w$ is the fixed slab width in transfer steps, and $i,j$ run through physical states of opposite fermion parity. Enlarging the two identical slab supports by fixed padding shifts both exponents and includes the corresponding transfer factors in the insertion. This argument applies for disjoint reflected slabs; the positive Gram is the one with the later unbarred insertion. It gives log convexity in the time lag by Cauchy–Schwarz. [Physical transfer for bounded slab sources][coherent] · [Original relative-time source moment argument](massless_hopping_spectrum.md)

For an upper bound uniformly in the separation use (4). The finite number of six-gluino terms in its right side have unitary color transports. The [source-minor bound][sign] with three pairs bounds their integrated absolute values by $C d_0(\beta)^{-3}$ eventually, where the source defines $d_0(\beta)^{-1}\le C(1+\beta)$. At fixed large $R$, (1) gives $H(R)=\lim_N H_N(R)>0$ and $H(R+1)/H(R)\to1$. Log convexity between the two fixed lags and $N/3$, followed by this polynomial upper bound, proves (2). It also proves that every fixed neighboring clock ratio tends to one at $d/N$ in a compact subinterval of $(0,1)$, by convexity and the same two-sided bounds. The proof applies in the negative part of the mass window of the cited microscopic and sign estimates when $m_N\to0$. No assertion at the fixed negative endpoint follows from this argument.

The spin estimate also pays a normalization cost for the November chiral graded comparison. For any unit external spin row let $c_N$ be its reflected norm from $\beta\mathcal G$ at this clock, with the same spin adjoint used in (2). The transfer weights of each row are positive. At large fixed $R$ the limiting spin Gram is $252 I_4/(\pi^6 R^{11})+O(R^{-12})$. In the log-convexity bound use the smallest eigenvalue at $R+1$ divided by the largest at $R$. This gives $\log c_N/N\to0$ uniformly in the unit spin row. Use this odd mark in an independent copy of the original signed functional. For admissible odd tests the doubled reflected reading is $c_N$ times the original Gram entry, since reversal of two odd words and commuting the independent odd factors give two minus signs. In the donor's multiplicative reflection this is exactly the product handled by its two odd phases in Lemma multiplied. Consequently an error at most $\exp(-\kappa N)$ on each of these admissible doubled readings gives error at most $\exp[-\kappa N+o(N)]$ after division by the physical norm, for every fixed $\kappa>0$. This computes the divisor on the stated bare trajectory. The doubled comparison on the actual tuned trajectory is an additional hypothesis. [Chiral cone product and its hypotheses][cone] · [Finite buffered positivity][buffer] · [Original versus donor reflection](odd_buffer_review.md)

The autocorrelation in (1) tests the gauge-force part of the native Ward breaking. A quantitative bound on its mixed pairing with the complete Ward probe at the mass-tuning scale, together with the other terms of the original Ward identity, remains open.

[cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L36
[buffer]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L23-L30

OpenAI Codex AI reviewers scope_review and transfer_review independently derived the site factors and the coefficient $63/\pi^6$ for (3). The [exact replay](check_wilson_force_cubic.py) checks the four-direction Wick table, spin reflection, Fierz identity and the zero-total-momentum example.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ead85b3488622eb0723ad50c6f3e8db4b5ec380f
[fierz]: ../ward/EXACT_FERMION_FORCE_FIERZ_REMAINDER.md
[joined]: ../ward/NATIVE_JOINED_CLOVER_WILSON_FORCE.md
[joint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/joint_microscopic_gluino_curvature.md
[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md
[coherent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/physical_resolution_transfer_bound.md
