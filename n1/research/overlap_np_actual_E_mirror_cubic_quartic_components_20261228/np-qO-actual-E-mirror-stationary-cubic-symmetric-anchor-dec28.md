# Directed actual stationary cubic E cross, symmetric true-cover affine moment fixture

This is the numerical supplement to the independently accepted centered Q2 / cubic source-cross note and the independently accepted BCH coordinate-piece note. Primary November PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, actual (8.15)-(8.19), (8.35), (9.5)-(9.6),(9.22), Lemma16.1. From the actual original first-Wilson-step centered cubic stationary action, compute the entire mixed \(K_1^O:K_1^S\) scalar in a deliberately explicit **symmetric anchored finite cover-moment Fourier fixture**. This is not an arbitrary finite torus affine background or the actual selected delayed hierarchy.

## 1. Correct finite anchoring and symmetric polarization

The prior algebra note derived the true-cover moment product. On the infinite cover it is immaterial which of the two response factors carries a linear coordinate. On a finite sample the two allocations differ by wrap terms and must not be conflated. Fix an actual source pair x,y. For scalar kernels U(z−x),V(z−y) and period P (fine or coarse according to the summation), the two anchored true-cover moment periodizations are
\[
 I_x=\sum_{m,z}z_\mu U(z-x)V(z-y-mP),\qquad
 I_y=\sum_{m,z}z_\mu U(z-x-mP)V(z-y).
\]
Both series are legitimate by the original exponential true-length symbol bounds. Changing z and relabeling m in I_y turns their average into
\[
 (I_x+I_y)/2=\sum_{m,z}(z_\mu-m_\mu P/2)U(z-x)V(z-y-mP).
\]
Writing \(z_\mu-m_\mu P/2=(z-(x+y+mP)/2)_\mu+(x+y)_\mu/2\) shows that the symmetric average is precisely periodization of the **centered affine moment relative to the two actual source anchors**, with the original unshifted affine coordinate of their midpoint restored. It preserves interchange of the two perturbing sources, as required by the symmetric classical polarization (9.22). Equivalently it is the true-cover analytic vertex differentiation with symmetric perturbation momentum routing p−q/2 and −p−q/2 as the affine wave momentum q tends to zero, with the finite actual source position phase kept. The unshifted x,y are the actual source stencil labels; the finite period never defines a nonquantized uniform-flux configuration. This is an exact definition of the structural finite moment test. It does not assert that an arbitrary finite physical scheme must use this periodization before the cutoff-first limit. No uniform convergence estimate to the actual selected hierarchy is inferred.

The checker evaluates both anchors and their symmetric average. In the Wilson mixed M_rs expression, a0-anchor differentiates the U factor, a1-anchor differentiates the V factor. In the noise cross \(r_U M_V-r_V M_U\), a0-anchor differentiates residual r_U in the first term and predictor kernel M_U in the second; a1-anchor does the converse. Constants are the same in both. In particular differentiating the residual in both terms is **not** a common anchor; it was only an earlier exploratory termwise periodization. The corrected checker does not use that choice to report the complete cross fixture. The two directed anchors quantify the finite wrap dependence explicitly.

## 2. Analytic outward derivatives and actual stationary column
The checker uses the actual full stationary column (8.15), including the longitudinal gradient representative, in midpoint coordinates. At first-step Wilson input H=I, write
\[
 \lambda(c)=\frac{\hat p^TEc}{\rho},\quad
 E_l=\frac{b_l/D_l}{\sum_m b_m^2/D_m},\quad
 (A_{0,l})_{ij}=L^{-4}(f_{l,i}/D_l)(K_0)_{ij}+\hat q_{l,i} E_l(E_j\hat p_j/\rho),
 \quad \rho=\hat p^TE\hat p .
\]
Here E,K0,f,D are the literal alias data of the earlier verified flat source sum, \(b_l\) is the centered smoothing multiplier, and \(G^*_{l}=1/D_l\) is the actual scalar trace covariance choice at top. The gradient distribution is not dropped even when a source's first-background row has longitudinal component. Complex Lie-plane source coefficients multiply this real analytic matrix. In the midpoint convention the factors i in q_l and −i in lambda cancel in the second term. Differentiate all quantities with real interval first jets in p1,p2, using product and quotient rules. At the zero fine component, the line ratio \(\hat p_i/\hat q_i\) has exact value L and derivative zero. At harmonic p=0, use the primary exact analytic A0 principal L^-1 I, higher aliases vanish to order J from (8.19), and principal first derivative zero by signed midpoint reflection parity (diagonal entry even in all axes; an offdiagonal entry odd in the two component axes). Also K0(0)=0 and first derivative zero by the same analytic operator estimates and even/mixed parity. These replacements are analytic removable values, not pointwise omission of a near-harmonic pole. All denominators on nonzero real mesh points are interval-positive. As an additional exact numerical invariant, for every mesh point and both derivatives the directed intervals for \(Q_1 A_0-(I-\kappa^{-1}K_0)\) contain zero componentwise. The coarse residual derivative includes the midpoint-to-basepoint phase on each direction.

For mixed centered predictor symbols the actual first frame mean and exact line expressions are those of the peer-reviewed previous note. Each ordered pre-set carries rational multiplicity \(|S|!(3-|S|)!/24\). The signed path geometric quotient has removable k_t=0 values: if \(F_{\alpha,S}\) denotes the exact weighted product moment after removing phases on S and \(P_t\) is the uniform patch phase average, the frame coefficient is
\[
 \frac{i}{\hat k_t}\prod_{j\in S}P_j
       (P_t F_{\alpha,S\cup\{t\}}-F_{\alpha,S}).
\]
At k_t=0 its removable value is the same product times \(F_{\alpha+e_t,S\cup\{t\}}\). Its derivative in k_t is the product times \(i(F_{\alpha+2e_t,S\cup\{t\}}-\mu_D F_{\alpha,S\cup\{t\}})/2\), by the centered uniform endpoint expansion \(P_t=1-\mu_D k_t²/2+\ldots\), \(\hat k_t=k_t+O(k_t³)\). For the p derivative divide by L. All nonzero quotient derivatives are directed; derivatives in other axes act only on the relevant moment and patch product. The checker implements these exact removable derivative formulas for both anchors. Weighted moments needed through degree three and patch phase/derivatives are finite sums of exact integer smoothing multiplicities and trig powers. Both mode sources use the actual (8.15) derivative, not a finite difference.

The Wilson part includes all literal fine plaquette anchor/shift affine moments, the centered noise part all four directions, both source polarizations, actual 24-order means. It uses the exact previous derivation of the cubic source cross coefficient −1/32. No second-frame logarithmic jets are substituted: weighted mean cancellation proves they do not enter this centered cubic output. No curved gauge projection is dropped: the background and perturbations are inserted in the actual centered stationary representative, and its left-coordinate BCH contribution is added separately with the true source stencil.

## 3. Directed numerical scope
Intervals use the prior verified binary64 outward arithmetic, Machin π, bounded sine/cosine polynomial tails and conservative absolute sum error. Complex products are two real interval pairs, phase powers by finite recurrence. No heuristic finite differences enter the final code. The exact stationary identity checks are executed before the source contraction. The structural L3,J6,κ1,n4 fixture yields:
- common a0 anchor W [0.5900399003450881,0.5900416531594976], N [−0.08402529889788844,−0.08402501007698401], sum [0.5060146014471996,0.5060166430825137];
- common a1 anchor W [0.5193980830187055,0.5193988487838461], N [−0.08144937898548099,−0.08144889867023271], sum [0.43794870403322445,0.4379499501136135];
- symmetric anchor cubic W+N [0.4719816527402118,0.4719832965980638].
The nontrivial difference of the small-mesh anchors verifies that a casual reassignment of the affine derivative to another periodized factor is not exact. In the true cover these expressions are equal by summation; the symmetric finite fixture preserves the original perturbation polarization without predicting a cutoff error.

The separately verified left BCH full-momentum contribution at this n4 is [0.16617516177151337,0.16617516177210567]. Thus the complete symmetric structural finite **K1 cross scalar** is outward [0.638156814511725,0.6381584583701696] (a conservative round-out of the sum). The present first-step coefficients are structural finite-mesh evaluations, including n4 smaller than the geometric side requirements of some actual delayed stages; the literal kernels and relative cover moments are used exactly but no fully admitted selected trajectory value claimed. The remaining \(K_0^O:K_2^S\) term, full inherited action and physical source matching are separate.


## Larger author-run structural mesh
Using the same exact checker (n8,batch128), common a0-anchor W+N [0.4929539567948253,0.492955491113327], a1-anchor [0.49283280260869455,0.4928339619263949], symmetric W [0.6356446934121517,0.6356456487905235], N [−0.14275131371039218,−0.14275092227066224], total [0.4928933797017598,0.49289472651986116]. The separately same-mesh BCH sum is [0.15521838321764136,0.155218383218222]. Combined full K1 cross in this larger structural symmetric fixture is [0.648111762919401,0.6481131097380833]. The reduced finite anchor discrepancy is directly observed, not asserted as a rigorous cutoff-error bound. Independent replay below is n4 only; n8 is author-run exact same algorithm.

## Independent audit
944_ward_math narrow ACCEPT, independent exact n4/64 replay exit0 reproducing common a0, a1 and symmetric output intervals. I_y change of variables yields midpoint z−mP/2; both distinct finite anchors retained. Wilson factor moment and noise common anchor differentiate residual/predictor according to actual source identity; full longitudinal A0 and derivative/Q1A0 invariant checks, harmonic parity, k_t=0 derivative i(F2−252F0)/(2L), 55-patch variance252 and directed interval primitives correct. Prior −1/32 color convention retained. Not actual periodic nonquantized flux or selected delayed hierarchy; no K0:K2 or physical h_E claim.
