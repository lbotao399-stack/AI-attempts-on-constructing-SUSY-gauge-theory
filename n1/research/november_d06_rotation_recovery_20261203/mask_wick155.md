# R155: a true extensive-mask conditional Wick theorem for linear and quadratic tangent innovations

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626, native Dot author. Base 9eea2dd04ee9411dae9de74dc4cf719681b45be2; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Homogeneous real strict subpole, even all-AP, β=4 log N, actual R134 positive compact representative of the original signed integrated observables. Exact sources clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 §§1–2, mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c (actual conditional scalar gap), mask_gap_review154.md 6f163c716e4761f1edce4de00e525286f8649507 (strong fibers, maximal mask), mesh_entropy154.md 0825f07bd71afb953f6977c7adc068e0f30cb715. No Codex. This is a conditional statement about **gauge-link innovations**, not Wick factorization of physical sources and not a continuum theorem.

Let S be any deterministic no-shared-plaquette mask, including a full quarter-density color. Fix any strong exterior y so \(\lambda_e=\beta |B_e(y)|\in[3\beta/8,6\beta]\) for each editable link. In left-aligned unit-quaternion coordinates \(b_e^{-1}U_e=(c_e,u_e)\in S^3\), \(b_e=B_e/|B_e|\), put \(\eta_e=\sqrt{\lambda_e}\,u_e\in\mathbb R^3\), \(x_e=\eta_e-E_y\eta_e\). The resulting \(3|S|\) real coordinates are NOT assumed independent. For any vectors a,z and any real symmetric block matrices B,D (including arbitrary globally supported cross-link entries), define
$$
 \mathcal F_{a,B}=a^\top x+x^\top Bx,\qquad
 \|a,B\|_*^2=\|a\|_2^2+\|B\|_{\mathrm{HS}}^2.
$$
For \(H=C(1+\log\beta)^2\) one has on **every** such strong exterior
$$
 \left|\operatorname{Cov}_y(\mathcal F_{a,B},\mathcal F_{z,D})
            -a^\top z-2\operatorname{tr}(BD)\right|
       \le C(1+H)\beta^{-1}\|a,B\|_*\|z,D\|_*.        \tag{1}
$$
A bound at extensive mask size with a Hilbert–Schmidt, not absolute-entry, error. Coefficients can be functions of held y; freeze them in this conditional statement. The comparison is for **centered fluctuations**, not means of quadratic forms with huge trace. The small-batch total-variation result of the companion theorem alone does not imply (1) for all B.

## 1. Actual law, sphere identities, and drift bounds

In aligned coordinates the log density is \(\ell=\sum_e\lambda_e c_e+F\), where \(F\) is the full actual compressed Wilson–Majorana log at the held y, pulled through a product isometry. Do not cut any mixed fermion loop. The R134 budgets remain \(\|\nabla_e F\|\le C\), \(\|\nabla^2 F\|_{\rm op}\le H\). The positive generator \(L=-\Delta-\nabla\ell\cdot\nabla\), with inner product in the true conditional probability, satisfies \(\langle f,Lg\rangle=E_y(\nabla f\cdot\nabla g)\) and \(\mathrm{Var}_y(f)\le C\beta^{-1}E_y\|\nabla f\|^2\) by the weighted-mask result (ordinary scalar gap is sufficient here). It is auxiliary stochastic dynamics, not the original transfer operator. Single-link conditional laws, fixing all other editable coordinates, differ from their tilted-sphere \(\nu_{\lambda_e}\) by bounded density ratios using the **uniform** O(1) oscillation of F in that link. Thus for each fixed power k, \(E_y(1-c_e)^k\le C_k\beta^{-k}\) and \(E_y|\eta_e|^{2k}\le C_k\), uniformly also in the further conditioning. Direct radial proof: with \(\theta\) the S³ distance from north, use \(\sin\theta\le\theta,\ 1-\cos\theta\le\theta^2/2,\ 1-\cos\theta\ge 2\theta^2/\pi^2\) in the numerator and integrate \(\theta\le1/\sqrt{\lambda_e}\) for the denominator. Then \( |\eta_e|^2=\lambda_e(1-c_e^2)\le2\lambda_e(1-c_e)\).

Let \(\Lambda=\bigoplus_e\lambda_e I_3\). The actual tangent-coordinate carré du champ is block diagonal
$$
 \Gamma_e(\eta_i,\eta_j)=\lambda_e\delta_{ij}-\eta_i\eta_j,\quad
 \nabla c\cdot\nabla\eta_i=-c\eta_i,\quad
 \Delta\eta_i=-3\eta_i,\quad \nabla^2\eta_i=-\eta_i g_{S^3}.
$$
These are the round-sphere restrictions of Euclidean coordinates; the group metric is the unit quaternion metric throughout. Write \(Lx=\Lambda(x+\rho)\), where \(\rho=\delta-E_y\delta\) and
$$
 \delta_e=(c_e-1+3/\lambda_e)\eta_e-\lambda_e^{-1}(D_e\eta_e)\nabla_e F .
$$
Indeed \(L\eta_e=\lambda_e(\eta_e+\delta_e)\), and zero mean of \(L\eta_e\) gives \(E_y\eta_e=-E_y\delta_e\). No relation between microscopic \(\lambda\) and a pole/physical mass is used.

The full derivative matrix \(D\rho=D\delta\) is the sum of a **block-diagonal** random matrix T and a matrix V with deterministic operator bound. Uniformly in the fiber,
$$
 (E_y\|T_{ee}\|_{\rm op}^4)^{1/4}\le C/\sqrt\beta,\qquad
 \|V\|_{\rm op}\le CH/\sqrt\beta.                                  \tag{2}
$$
For T use the derivative of the radial coefficient times \(\eta_e\) and its own derivative, bounded by \(C[\sqrt{\lambda_e}(1-c_e+1/\lambda_e)+|\eta_e|^2/\sqrt{\lambda_e}]\); also differentiating \(D_e\eta_e\) in the fermion term gives \((\nabla_e^2\eta_e)\nabla_e F/\lambda_e\), bounded pointwise by \(C/\sqrt{\lambda_e}\). The remaining matrix is composition of \(\bigoplus_e D_e\eta_e/\lambda_e\) with the full Hessian of F. Its bound is an operator bound, **not** an absolute sum over O(R⁴) neighboring sites.

For deterministic v, \(D x\) has op norm ≤\(C\sqrt\beta\). The gap gives \(\|\operatorname{Cov}_y x\|_{\rm op}\le C\). Applying the same gap to \((v\cdot x)^2\), whose derivative is \(2(v\cdot x)(D x)^\top v\), yields \(E_y |v\cdot x|^4\le C\|v\|_2^4\). By (2) and the gap,
$$
 \|\operatorname{Cov}_y\rho\|_{\rm op}\le C(1+H)^2/\beta^2.          \tag{3}
$$
The exact IBP with \(L(v^\top\Lambda^{-1}x)=v^\top(x+\rho)\) gives
$$
 \operatorname{Cov}_y(v^\top x,w^\top x)
 = v^\top w-\sum_e\lambda_e^{-1}E_y[(v_e^\top\eta_e)(w_e^\top\eta_e)]
       -\operatorname{Cov}_y(v^\top\rho,w^\top x).
$$
Hence \(\|\operatorname{Cov}_y x-I\|_{\rm op}\le C(1+H)/\beta\). All bounds are uniform for normalized v even with extensive supports. No auxiliary product claim was used for the actual \(\rho\) or x.

## 2. Solve the Gaussian quadratic Poisson equation with the real heterogeneous rates

For symmetric B define \(U_{ef}=B_{ef}/(\lambda_e+\lambda_f)\), so \(U=U^\top\), \(\Lambda U+U\Lambda=B\), \(\|U\|_{\rm HS}\le C\beta^{-1}\|B\|_{\rm HS}\), and \(\|\Lambda U\|_{\rm HS}\le C\|B\|_{\rm HS}\). The actual generator obeys the exact identity
$$
 L(x^\top Ux)=x^\top Bx-\operatorname{tr} B+R_B,\qquad
 R_B=2\rho^\top\Lambda Ux+2\sum_e\eta_e^\top U_{ee}\eta_e.           \tag{4}
$$
The sign of the sphere correction is positive, because the generator is positive and the product second derivative subtracts \(2\Gamma\). In particular use centered x for the drift term; replacing it by uncentered η would introduce an unjustified dimension-sized mean contribution.

**Bound the centered residual in the Hilbert–Schmidt norm.** Put \(A=2\Lambda U\). For \(R_1=\rho^\top A x\),
$$
 \nabla R_1=(D\rho)^\top A x+(D x)^\top A^\top\rho .
$$
By (3) and the uniform \(D x\) bound, the second term has mean squared norm \(\le C(1+H)^2\beta^{-1}\|A\|_{\rm HS}^2\). For the first term, V in (2) has the same bound by \(E\|A x\|^2\le C\|A\|_{\rm HS}^2\). For the T term do **not** take a supremum over all mask sites: sum
$$
 \sum_e E[\|T_{ee}\|^2\|(A x)_e\|^2]
 \le \sum_e(E\|T_{ee}\|^4)^{1/2}(E\|(A x)_e\|^4)^{1/2}
 \le C\beta^{-1}\|A\|_{\rm HS}^2 .
$$
The last step is the L4 estimate for centered linear coordinates, separately in each block's three rows. For \(R_2=2\sum_e\eta_e^\top U_{ee}\eta_e\), the squared gradient integrates to \(\le C\beta\sum_e\|U_{ee}\|_{\rm HS}^2\le C\beta^{-1}\|B\|_{\rm HS}^2\) by the one-link moment. The actual scalar gap now gives
$$
 \sqrt{\mathrm{Var}_y R_B}\le C(1+H)\beta^{-1}\|B\|_{\rm HS}.         \tag{5}
$$
Separately, \(\mathrm{Var}_y(x^\top D x)\le C\|D\|_{\rm HS}^2\): use the same gap, \(\nabla(x^\top D x)=2J_x^\top D x\), with \(J_x\) the coordinate Jacobian of norm \(O(\sqrt\beta)\), and the covariance cap for centered x. This does not require estimates on any noncentered mean of a matrix mark.

## 3. Covariances and the actual radial star

Apply (4) and IBP to \(g=x^\top D x\). The main gradient pairing is exactly
$$
 4E_y[(Ux)^\top\Lambda D x]
    -4\sum_e E_y[((Ux)_e\cdot\eta_e)((D x)_e\cdot\eta_e)] .
$$
The first term is \(4\operatorname{tr}(U\Lambda D)\) up to \(C(1+H)\beta^{-1}\|B\|_{\rm HS}\|D\|_{\rm HS}\), by the covariance op estimate and the two Hilbert–Schmidt norms. Symmetry of U,D and the anticommutator identity give \(4\operatorname{tr}(U\Lambda D)=2\operatorname{tr}(BD)\). For the second term, twice apply Hölder with fourth moments for the two centered linear block rows and \(\eta_e\), then sum via Cauchy: its absolute size is ≤\(C\|U\|_{\rm HS}\|D\|_{\rm HS}\). Finally (5) bounds \(\operatorname{Cov}_y(R_B,g)\). This proves the quadratic part of (1). For the mixed linear–quadratic part use \(L(a^\top\Lambda^{-1}x)=a^\top(x+\rho)\); the constant-\(\Lambda\) gradient part is \(2E_y a^\top D x=0\), the \(\eta_e\eta_e^\top\) correction carries factor \(\lambda_e^{-1}\) and the same per-block Hölder estimate, and the drift covariance is bounded by (3). Linear–linear was already proved.

For the **exact** Wilson star curvature charge \(Q_e=\lambda_e(1-c_e)\), the identity
$$
 Q_e=\tfrac12|\eta_e|^2+\tfrac{\lambda_e}{2}(1-c_e)^2
$$
holds even on the south hemisphere. For arbitrary weights w the last sum, centered, has L² norm ≤\(C\beta^{-1}\|w\|_2\) by the gap and the radial moment derivative \(\lambda_e(1-c_e)\nabla c_e\). Also \(\|m_e=E_y\eta_e\|\le C\beta^{-1/2}\) by \(m_e=-E_y\delta_e\). Thus expanding \(|\eta|^2=|x|^2+2m\cdot x+|m|^2\), the error of the mixed term uses the **mixed part of (1)**, not a crude triangle on the norms. Uniformly in all extensive w,z,
$$
 \left|\operatorname{Cov}_y\Big(\sum w_e Q_e,\sum z_e Q_e\Big)
                  -\tfrac32\sum w_e z_e\right|
       \le C(1+H)\beta^{-1}\|w\|_2\|z\|_2.                         \tag{6}
$$
The different \(\lambda_e\)-normalized chord convention in the independent Gaussian pilot leaves \(Q_e\) itself unchanged as an exact gauge action summand. On a sharp quarter mask their sum plus the held \(\beta(6-|B_e|)\) terms is the actual Wilson action. Equation (6) is about the conditional fluctuation, not that retained staple term. It is stronger than an asymptotic for a fixed number of links; it still does not compare the total star fluctuations to physical scalar \(q_x\), nor remove any full E14 mixed contact/fermion term.

All formulas are inside the actual positive representative on strong exteriors. Weak exteriors are rare under the homogeneous calibrated positive base by R154 (with the established original comparison for bounded integrated tests) (at most \(CN^{-547/32}+\mathrm{sp}\) over the mask); a desired physical transfer still has to price the actual complete bounded test including contacts. No guarantee of an original signed conditional on maximal dense masks. The new coercive piece is the normalized covariance of arbitrary linear–quadratic staple-frame innovations, not a rotation bound for induced exterior means, a global four-color gap, D06 closure, or Wilson→overlap transfer. Finite Lean and exact finite checks support the displayed sphere/product algebra, Hilbert–Schmidt comparison and physical bookkeeping, not the compact-manifold dynamics or the asymptotic field theory.
