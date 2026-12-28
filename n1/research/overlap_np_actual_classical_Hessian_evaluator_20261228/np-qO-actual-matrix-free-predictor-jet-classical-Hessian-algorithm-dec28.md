# Matrix-free exact local predictor jet and classical Hessian contraction algorithm

This is an explicit algorithmic supplier for the missing actual generated classical Hessian contraction \(\mathfrak h_E\). It uses the literal nonlinear minimizing frames and true bond sample average of November §7.1, not a substitute model row. It materially reduces the number of operations needed to differentiate the actual local predictor. The complete selected classical tensor arrays and numerical contraction are still not instantiated in this note.

## 1. Replace the all-pair frame path sum by four one-dimensional exact averages

Primary November continuum-yang-mills-theory.pdf, repository yang-mills-group/OpenAI-informal-20261115 commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02 PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb. The literal root-frame criterion/objective is §7.1 printed pp.36–38, and §8.7.2 pp.70–72 derives its analytic minimizing condition using the nearest-group point to the pair average \(m_x=p_0^{-1}\sum_{z,\pi} h_z U(\gamma^\pi_{xz})^{-1}\), with uniform order average understood. Work with the actual rectangular patch D (side n, p0=n^4), each edge's original orientation and every original coordinate order. We are in its admitted strict analytic minimizing chart. The rooted solution is equivalent to the unique uniformly mean-zero logarithmic solution by the actual constant-left recentering of §8.7.2 and Lemma9.2(9.12).

For a matrix/quaternion function f of fine sites in D define the exact right-transport line average
\[
 (M_i f)(x)=n^{-1}\sum_{z_i} f(x_1,\ldots,z_i,\ldots,x_4)
              U((x_1,\ldots,z_i,\ldots,x_4)\to x).
\]
The path in this expression is the straight coordinate line. For a particular fixed transverse coordinate tuple, let \(G_i(u)\) be the prefix transport from the first vertex of its line to coordinate u, with original reversed edges read as inverses. Then
\[
 U(z\to x)=G_i(z_i)^{-1}G_i(x_i),\quad
 (M_i f)(x)=
    \left[n^{-1}\sum_{z_i} f(z)G_i(z_i)^{-1}\right]G_i(x_i).        \tag{1}
\]
This is an exact ordered matrix identity; no path commutation is invoked. Prefixes and the sum on each line require O(n) products, and evaluation on the full box costs O(p0) group/matrix operations per direction. The identity also holds for gauge-covariant source derivatives and in any finite formal coefficient ring, since all multiplication orders are preserved.

For a fixed actual order \(\pi=(i_1,i_2,i_3,i_4)\), the all-site pair sum
\[
 p_0^{-1}\sum_z h_z\,U(\gamma^\pi_{xz})^{-1}
       =(M_{i_1}M_{i_2}M_{i_3}M_{i_4}h)(x)                       \tag{2}
\]
follows by performing the innermost coordinate sum last in the path and successively adding the inverse connector on the right. It can equally be verified by expanding the four independent coordinate sums: the inverse path is multiplied in reverse order, exactly as in the primary objective. Hence the actual frame mean map is
\[
 m(h,U)=\frac1{24}\sum_{\pi}M_{i_1}M_{i_2}M_{i_3}M_{i_4}h .
\]
This replaces the naïve O(24 p0² × path length) pair evaluation by O(24 × 4 × p0) matrix operations and storage O(p0) for each intermediate field. It changes no physical local path, orientation, averaging probability or normalization. All support remains the original complete box and its original tests; prefix reuse is an arithmetic optimization, not a shortened path-support assignment. For exact derivatives each original path incidence still has its complete dependence. This is particularly useful at the primary patch sizes \(n\asymp_J L\), where a dense pair Hessian is prohibitive.

## 2. Exact formal jet solution of the original nonlinear frame near flat

Let \(\alpha_x\) be fine frame log variables on the uniformly mean-zero slice \(\sum_x\alpha_x=0\), \(h_x=\exp\alpha_x\). On SU(2), identify unit quaternions, with the actual fundamental chord metric. The nearest-group projection of a nonzero quaternion m in its identity chart is \(\mathcal U(m)=m/\sqrt{\bar m m}\), with positive real square-root branch at identity. For the true minimizer this is the exact coordinate condition of primary §8.7.2, including self transports and inverse-paired orders. Let \(\mathcal R\) be the actual common-left-log recentering: multiply all unit frames by a common \(\exp c\) solving the mean-zero logarithm equation. In formal series at flat the linear derivative of this scalar equation in c is identity. Thus the coefficients of c are solved in increasing degree by subtracting the known mean of the logarithms at that degree; all lower terms stay fixed.

Consider the finite formal map
\[
 {\cal L}(\alpha,U)=\log \mathcal R\big(\mathcal U(m(\exp\alpha,U))\big).
\]
The actual analytic minimizing frame on the mean-zero slice is a fixed point: stationarity gives each coordinate's nearest point, and the recentering does nothing to the mean-zero representative. At flat, the derivative in a mean-zero input \(\delta\alpha\) of the pair average is its global mean, hence zero. The derivative in \(\alpha\) of this fixed-point map restricted to the mean-zero slice is therefore exactly zero. This statement does not require global convergence of the raw nearest-point iteration away from the primary analytic branch. The primary existence and uniqueness of the actual minimizing germ are already supplied independently by §8.7.2/Lemma9.2.

Use an actual constant Cartan external affine test \(\epsilon t B\) and an arbitrary fine left-log perturbation parameter \(\eta\). To compute the mixed predictor row \(J(B)\) and its two affine derivatives it suffices to work in the truncated ring with \(\epsilon^3=0,\eta^2=0\) (six coefficient slots per matrix entry), keeping all terms through \(\epsilon^2\eta\). Fine links are obtained by the literal left exponential perturbation, using the prescribed tree coordinates; inverses by the formal unit quaternion inverse. All exponentials, log, square-root inverse and recentering expansions are finite polynomials with known coefficients at the identity branch. If the true affine stationary mean is in a root-tree gauge, build that exact formal gauge transform from the original path transports; do not use a separate gauge model. Its root covariance leaves the corresponding Q samples unchanged.

Starting with \(\alpha=0\), evaluate (1),(2), quaternion projection and recentering degree-by-degree. At degree k the new coefficient \(\alpha^{(k)}\) depends only on the earlier coefficients and the input fine link jet, because \(D_\alpha\mathcal L=0\) at degree zero and the output's constant is zero. Therefore iterative replacement through each degree determines the unique formal fixed-point jet in finitely many evaluations, exactly equal to the Taylor jet of the actual minimizing frame. This is a triangular coefficient solve, not a numerical iterative convergence assertion at nonzero field. For more external directions use their own nilpotent symbols and polarize; for the E mirror test one constant Cartan external direction and one internal direction suffice for J. Use exact rationals/algebraic coordinates or directed interval arithmetic as dictated by the actual input.

Convert to rooted frame by the original constant-left factor
\[
 h^{\rm root}_{y,x}=(h^{\rm unif}_{y,Ly})^{-1}h^{\rm unif}_{y,x}.
\]
For the actual forward bond sample \(h^{root}_{y,x}U(x\to x+Le_i)
(h^{root}_{y+e_i,x+Le_i})^{-1}\), the straight connector can reuse its own axis prefix transports from (1); both actual endpoint frames and every prescribed sample weight w are kept. Its true unique minimizing bond mean is the unit quaternion projection of the weighted Euclidean mean, giving the native Q jet. The relative-noise derivative on the matched background is \(J(B)=D_V\operatorname{Im}(U Q^{-1})\) in the original unit Lie coordinates (not the model gradient-free stationary column). Exact polynomial coefficient extraction of the internal symbol η supplies that whole row, and the \(\epsilon\eta,\epsilon^2\eta\) coefficients are its mixed background jets. No derivative of a hard fallback branch is taken; the entire algorithm is the admitted actual deterministic near-flat germ. Hard branches remain separately handled by the earlier actual source-tail estimates.

## 3. Practical matrix-free Hessian contraction with the original classical action

The reviewed mixed-fluctuation reduction gives the exact classical identity on matched Cartan
\[
 K_s^{cl}(B)=\kappa I-\kappa^2 J(B)H(B)^{-1}J(B)^T,\quad
 \mathfrak h_E=\text{the original E mirror component of }
                    P_{FF}(D^2O:K_s^{cl}) .
\]
The true fine tree-slice H(B) at the matched predictor is
\[
 H(B)=K_f^{cl}(V_0(B))+\kappa J(B)^TJ(B);
\]
the possible nonlinear noise second-derivative term is multiplied by the noise first derivative, zero at n=1. \(K_f^{cl}\) is the **actual** fine inherited unit gauge action's left Hessian on the matched background, with its base metric and transported cubic/quartic path arrays computed by the previous true classical recursion. No independent approximate Hessian is substituted. At the fixed required external derivative order use its explicit link/path polynomial Taylor expansion; a second fine linear variation \(\zeta\) yields coefficients through \(\epsilon^2\eta\zeta\) (12 slots) of the true action in the same finite ring. At a matched Cartan stationary background the external field itself is the exact gauge-transformed affine field proved earlier, not a separately computed nonlinear mean.

For the contraction one need not form a dense matrix H(B) on all surviving fine links, or its full inverse. The source Hessian \(D^2O\) reads only the finite true coarse clover edge hull (with original color directions). To evaluate \(C(B)=J(B)H(B)^{-1}J(B)^T\) on any required local coarse input vector v in that finite list, use formal Taylor coefficients (not unnormalized derivatives):
\[
 H=H_0+\epsilon H_1+\epsilon^2 H_2,\quad
 J=J_0+\epsilon J_1+\epsilon^2 J_2,\quad
 x(B)=x_0+\epsilon x_1+\epsilon^2 x_2 .
\]
Then solve only three linear systems with the **actual positive flat slice operator** H0:
\[
 H_0x_0=J_0^Tv,\quad
 H_0x_1=J_1^Tv-H_1x_0,\quad
 H_0x_2=J_2^Tv-H_1x_1-H_2x_0 .
\]
Obtain \(C_rv=\sum_{i+j=r}J_i x_j\). All matrix-vector actions use the literal gauge-action paths and predictor jets above; adjoint actions can be obtained by reverse-mode transposition of the finite jet algorithm (or direct column evaluation on the finite needed direction list), respecting the original counting/Lie metric. This has a fixed finite number of external directions determined by the physical clover source, not by the fine lattice volume. It is not a new fitting equation.

The primary (8.37) gives a positive lower spectral gap c_L on the actual H0 and its original tree slice, including harmonics. At a finite admitted geometry a certified approximate solve can be used with residual bound
\[
 \|x-\widetilde x\|_2\le c_L^{-1}\|b-H_0\widetilde x\|_2;
\]
the positive gap and residual must be those of the true labeled operator. Materializing dense H is unnecessary if the matrix-vector products and their certified truncations are available. Conjugation/exponential row estimates of the original H inverse and path coefficient norms justify retaining a sufficiently large true local halo for the specified source contractions, with explicit original tail and residual errors; no assertion that disjoint fine vertices are independent or that discarded paths vanish exactly. On variable history supply the actual pre-ratio constants at that stage. The earlier true recursion/truncation bound for inherited classical r3/r4 gives an additional controlled error once the exact actual quadratic history is used.

This is a finite algebraic/linear-solver algorithm for the complete classical Hessian contraction at a given original manifest, and the leading source evaluation uses exactly the received actual \(K_s^{cl}=\kappa I-\kappa^2 C(B)\). Contract its coefficient matrices with the exact finite left Hessian of the original clover O at affine Cartan and apply the same E-mirror test. No separately fitted gauge propagator or arbitrary noisy scalar ensemble is needed for this classical ingredient. The remaining complete physical source mean symmetry/weak2 transfer and actual numerical classical data are still required as described in the previous proof. None of the algorithmic optimizations changes the original probability law or yields a numerical physical coefficient by itself.


## Exact arithmetic check and independent review

Accompanying check_np_actual_matrix_free_predictor_path_factorization_dec28.js uses a small four-dimensional quaternion patch with noncommuting unit link factors and arbitrary integer matrix test values. It compares every actual coordinate order's direct all-pair sum against the ordered composition of four prefix line averages. The common n^-4 normalization is removed on both sides. PASS 1944 exact quaternion output/order identities, not an example of a commuting scalar path or an asserted selected physical patch.

944math independently reviewed and accepted §§1–3: actual ordered right-transport prefix product, exact mean-zero fixed-point linear derivative cancellation and triangular analytic frame jet, exact rooted mean and original bond sample, ordinary-coefficient three-solve expansion of actual matched H=K_f+κJ^TJ, and need for literal inherited action truncation and actual gap/residual estimates. Independent exact checker replay EXIT0 PASS1944. No actual selected h_E, nonperturbative field action or score claim. Independent same-family review, not external refereeing.
