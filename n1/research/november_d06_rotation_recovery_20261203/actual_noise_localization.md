# Actual compact-link stochastic localization: paid initial and terminal scalar angular sectors

D06 Issue #300 / PR #303, human operator Renko6626, original Wilson–Majorana only. Input `ecd0e78dfaa18d58991cd641cb02d63a10caed02`. Native Dot root, independent native astra_measure (strong posterior observation), fresh_scope_audit (gauge-orbit information and actual curvature improvement); distinct proof and exact review. No Codex. We prove quantitative bounds for both ends of a new exact, same-history covariance representation. The middle interval still contains the original neutral scalar obstruction. No generic new Gibbs comparison, tuned mass claim or D06 closure.

## 1. Same actual normalized law and noisy observation

Keep the admitted logarithmic calendar $\beta=4\log N/K$, $V=N^4$, strict subpole strip, native good sign/gap and comass, and all-real seam restoration of [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md) (R78, blob 69cec95f49d52927e6a12e564e7cd27e2de68d43). The original reference is PR53 @548321c0d44bf166c895ad11d69bf25978425a54, `critical_mass_subpole_signed_chessboard.md` blob f2f17d338387bba7ef075c905fcffe116fae9151, (1)–(5). Use its actual positive compressed representative $\mu_r$ with log density $L=-\beta E_W+F_r$ relative to product Haar, complete link interaction diameter $R=Cr$ and $r\asymp\beta^2\log\beta$, $d\asymp\beta^3\log\beta$. Fixed-order actual compatible commuting source jets and all polynomial-bounded scalar readings transfer from the original signed normalized law with superpolynomial total variation/jet error. No conditioning a signed density on a noisy observation.

Write $U_e$ as a unit real quaternion $Z_e\in S^3$, one per stored oriented fundamental link (4V). Under the joint probability experiment first draw U from actual $\mu_r$, then attach independent four-component Brownian motions:
```
 J_e(t)=t Z_e+W_e(t),  t≥0.
```
No new gauge regulator or measure replacement: the hidden law is exactly $\mu_r$. The fundamental embedding, rather than the exact adjoint quotient marginal, retains literal finite-range prior interaction and avoids the latter's possibly nonlocal log density. The scalar source remains center blind; the observation is only an analytical filtration. A useful analogy is Gubinelli's [SISSA Lecture 4](https://mgubi.org/docs/teaching/sissa-2026/cqft_lecture_4.html), Remark 7.10 (measurement coordinate (7.18)), and [Lecture 5](https://mgubi.org/docs/teaching/sissa-2026/cqft_lecture_5.html), Appendix B (conditional covariance along localization, Proposition B.2). His underlying scalar Gaussian decomposition/log-concavity assumptions are not imported.

The Brownian likelihood for a constant hidden drift gives the posterior exactly
```
 dμ_(t,J)(U) = Z_(t,J)^-1 exp[Σ_e J_e·Z_e − t Σ_e||Z_e||²/2] dμ_r(U).
```
The quadratic term is constant, but the likelihood formula is retained. The time-t observation is sufficient for the entire observation filtration by Gaussian Brownian increments (conditional law of the path bridge given the final value is drift independent). Denote conditional expectation $E_t$. Innovation $d\widetilde W=dJ-E_t Z\,dt$ is Brownian in this filtration (conditional drift cancellation gives the martingale property, quadratic variation is identity). Differentiating the finite likelihood and using Itô, or the likelihood-ratio martingale formula, gives for any bounded real f
```
 d E_t f = Σ_e Cov_t(f,Z_e)·d tildeW_e .
```
This extends to $L^2$ by approximation and conditional contraction. $J_t/t\to Z$ almost surely, and the embedding is injective, so $E_t f\to f$ in L² by martingale convergence. Itô isometry and polarization give the exact covariance resolution
```
 C(f,g)= E ∫_0^∞ Σ_e Cov_t(f,Z_e)·Cov_t(g,Z_e) dt.         (1)
```
The product integrand is integrable after expectation by Cauchy–Schwarz and the two individual variance brackets. For any time interval I, the kernel $C_I(x,y)$ of the integral for the centered actual scalar mass marks $f_x=q_{r,x}-E q_{r,x}$ is positive semidefinite and $0\le C_I\le C$ as quadratic forms. The joint observation experiment is translation and proper-hypercubic invariant (link inversion and orientation permutations act orthogonally on quaternion coordinates and independent Gaussian noises), hence every $C_I$ is a convolution with Fourier bound $0\le\widehat C_I(k)\le M_N=C\beta^{15/16}$ on the same common selected mass as R61/R78. For mass averaging apply this at each mass and average the PSD inequalities, not a mixture-mass posterior. This is an auxiliary information time, not a physical transfer energy or a fine-link heat-bath time.

The mixed observable in (1) has an exact source interpretation: for the actual additive commuting local mass insertion $q_{r,x}=\partial_{m_x}F_r$ and fixed J,t, differentiating the finite normalized posterior gives $\partial_{m_x}E_t Z_e=\operatorname{Cov}_t(q_{r,x},Z_e)$, as the observation likelihood does not depend on the source. The hard problem is thus a **source-specific integrated mixed response** on one actual history. No uniform positive physical two-point estimate is inferred from this identity.

## 2. Early-time gauge-orbit information bound: first nontrivial support is a closed cycle

For any invariant mean-zero $f\in L^2(\mu_r)$ prove an early contraction, first without using weak curvature. Let $\lambda_t$ be the one-link output law for a Haar U and an independent $N(0,t I_4)$ noise. Relative to the product of independent such output laws, the conditional observation density given U is $K(U,J)=\prod_e k(J_e,Z_e)$ with
```
 M(j)=∫ exp(j·u) dHaar(u), k(j,u)=exp(j·u)/M(j), δk=k−1.
```
The independent output reference $\lambda_t(dj)=e^{-t/2}M(j)\gamma_t(dj)$, $\gamma_t=N(0,tI_4)$. Since $M(j)\ge1$ by Haar mean zero and Jensen,
```
 ∫ k(j,u) dλ_t(j)=1 for all unit u,
 ∫ k(j,u) dHaar(u)=1 for all j,
 ∫ δk(j,u)^2 dλ_t(j) = ∫k²−1 ≤ e^(3t/2)−1 ≤ Ct (t≤1).
```
The second-moment bound uses the Gaussian exponential moment at vector 2u and $1/M\le1$. Moreover for fixed p=1,2,3,4, uniformly u on the group, $\|\delta k(\cdot,u)\|_{L^p(\lambda_t)}\le C_p\sqrt t$ for t≤1: the pointwise bound $|\delta k|\le C|j|e^{2|j|}$ follows by comparing to the Haar integral in M≥1, and the reference output is a bounded-norm drift t plus Gaussian scale $\sqrt t$. The same argument and the mean-value theorem in the real quaternion coordinates give $\|k(\cdot,u)-k(\cdot,u')\|_2\le C\sqrt t\,\|u-u'\|$ (the line segment lies in the unit ball).

Put $L_f(J)=E_{\mu_r}[f(U)K(U,J)]$ and $\ell=L_1$; actual observation law has density $\ell$ relative to $\lambda_t^{\otimes 4V}$, and conditional mean is $L_f/\ell$. Expand $\prod(1+\delta k)$ over subsets S of stored edges. For each fixed observation J, if the undirected subgraph S has a leaf site, integrate the gauge rotation at that site (measure and f invariant; only one edge factor of S sees it). Its left or right translate is Haar, and $\int\delta k\,dHaar=0$, so that entire term vanishes. The same cancellation is valid for the likelihood $\ell_U$ of the observation after a uniformly independent site-gauge transform of a single fixed configuration U. No assumptions on loop independence or on gauge mixing. In particular observing any forest gives exactly no information about an invariant f.

The terms for different subsets S are orthogonal in the output product reference: any edge occurring in exactly one subset integrates to zero in j, pointwise in the hidden configurations in the two copies. The empty term of $L_f$ vanishes because Ef=0. For nonempty S, Cauchy–Schwarz with respect to hidden measure, then product-reference integration, gives
```
 ||E[f ∏_(e∈S) δk_e]||²_(L²(λ^E)) ≤ Var(f) (Ct)^|S|.
```
For the orbit likelihood $\ell_U-1$ the corresponding bound has Var(f) replaced by 1, uniformly in U by Jensen in the site gauges. Counts: the finite periodic nearest-neighbor graph for N>4 is simple, degree 8 and girth 4, so every connected nonempty leafless edge set contains at least four edges. Connected edge subsets of size n count at most $4V C_0^n$ (root edge and a length 2(n−1) spanning-tree traversal in the bounded-degree line graph encode the set). A general leafless set decomposes into disjoint connected components, and bounding the sum of their products by the unrestricted product of $1+(Ct)^{|\gamma|}$ over all connected leafless sets gives
```
 Σ_(S nonempty leafless) (Ct)^|S| ≤ exp(C V t⁴)−1 = η(t)
```
for t smaller than a fixed numerical constant. Consequently $||L_f||_2^2\le\eta\operatorname{Var} f$, and $\sup_U||\ell_U-1||_2^2\le\eta$, $||\ell-1||_2^2\le\eta$ by gauge invariance/Jensen.

Do not replace the observation denominator by 1. Split B={ℓ<1/2}, reference mass λ^E(B)≤4η. Uniformly in the prior orbit U,
```
 ∫_B ℓ_U dλ^E ≤ λ^E(B)+||ℓ_U−1||₂ sqrt(λ^E(B)) ≤6η.
```
On B, weighted Cauchy $|L_f|²/\ell\le E[f² K]$, whose integral is ≤6η Var f because f² is gauge invariant and we may average K over the orbit pointwise. On B^c, $|L_f|²/\ell\le2|L_f|²$. Thus without a source sup bound,
```
 Var(E_t f) ≤ min(1,8η(t)) Var(f).                       (2)
```
All objects on the actual finite product probability; no uniform lower posterior density or expansion of a signed logarithm. Positivity of the reference likelihood is literal. This replaces the generic no-symmetry early-information O(Vt) price by O(Vt⁴) for Vt⁴ small.

## 3. Actual weak-curvature gain in earliest information

We further use the **actual** local curvature input of R84 [center_quotient_covariant_transport.md](center_quotient_covariant_transport.md), blob cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1 (native fixed-box all-AP signed chessboard, transfer to $\mu_r$). In particular $E_{\mu_r}(1-\operatorname{Tr}_2 U_p/2)\le C/\beta$ uniformly for every fundamental plaquette. This is not an independent Gaussian weak-field assumption.

First improve the bad denominator price without using curvature. Set $\eta_0=Vt^4\le c$ for a fixed small c. Uniformly for a fixed U,
```
 ||ℓ_U−1||_4⁴ ≤ C η_0².                                  (3)
```
Proof: expand four nonempty leafless subsets in its fourth moment. With four separate orbit integrations, any union edge appearing just once cancels by the output-reference mean of its δk. Thus for union T of k edges, the number n of edge occurrences is at least $\max(2k,16)$ (each contributing subset has at least 4 edges), and each edge occurs 2–4 times. The union is leafless. There are at most 15^k ways of assigning occurrences to the four nonempty subsets. Hölder in each observation variable with the uniform L^p estimates above, independent reference variables, and probability gauge integrations bound absolute integrals by $C^k t^{n/2}\le C^k t^{\max(k,8)}$. If T has at least two connected components, sum weights $(Ct)^k$ by the connected-set product bound: the sum over at least two components is ≤$C(Vt^4)^2$ for $\eta_0\le c$. If T has one component with k≥8, count $CVt^8$ by graph traversal; if 4≤k<8, the exponent is still at least 8 and the finitely many sizes likewise cost $CVt^8$. This gives (3) since V≥1. The L4 bound for ℓ follows by Jensen. Hence λ^E(B)≤Cη_0²; uniform orbit $\int_B\ell_U\le\lambda(B)+||\ell_U-1||_4\lambda(B)^{3/4}\le Cη_0²$. The same weighted Cauchy argument in §2 pays the bad denominator by $Cη_0²\operatorname{Var} f$.

For the good denominator, refine the L² numerator. A connected leafless exactly-four-edge set on N>4 is precisely an elementary plaquette P. Average its product of δk over site gauges for fixed U, call it $A_{P,U}(J)$. This orbit average depends only on P coordinates. Gauge fix three edges of P to identity, keeping the fourth in the ordered plaquette holonomy (possibly inverse for stored orientation). Compare with the flat orbit term $A_{P,I}$. After a common subsequent site-gauge rotation, only that fourth factor differs. Left and right multiplication preserve the quaternions' Euclidean chord. The L² Lipschitz estimate above for that factor, three unchanged L² bounds $C\sqrt t$, independence under the product reference, and Jensen/Minkowski for the orbit average give
```
 ||A_(P,U)−A_(P,I)||₂ ≤ Ct² ||U_P−I||_quaternion .
```
Since Ef=0 and the actual law is gauge invariant, the term in L_f for P equals $E[f(A_{P,U}-A_{P,I})]$. Cauchy in U, $E||U_P-I||^2=2E I_P\le C/\beta$, give squared L² price $C\operatorname{Var} f\,t^4/\beta$. There are 6V elementary plaquettes. All other connected sets have ≥5 edges and cost $CVt^5\operatorname{Var} f$; sets of ≥2 components cost $C(Vt^4)^2\operatorname{Var} f$. Orthogonality still holds by distinct subsets. Together with the fourth-moment denominator control this proves the improved **actual neutral information inequality**
```
 Var(E_t f) ≤ C Var(f) [V t⁴/β + V t⁵ + (V t⁴)²],
 fixed t≤c,  Vt⁴≤c.                                   (4)
```
For arbitrary invariant L² f, no pointwise bound or derivative of f. The curvature gain uses the actual fundamental plaquette weak-energy mean, not merely the orbit symmetry. It does not control the interval on which Vt⁴ is large.

## 4. Strong-observation terminal sector: uniform true posterior spatial contraction

The complete range R and degree $\Delta\le C(1+r)^4$ of the finite prior link-interaction graph follow from R78's site trace densities; the posterior adds only one-link factors even though the hidden conditional is the full interacting law. A uniform one-link Lipschitz bound for the prior logarithm on the unit S³ metric is
```
 K_β = sup_(e,U) |∇_e L| ≤ C[β+r²(1+log d)].
```
The gauge action uses a fixed number of plaquettes; the fermion part is the polynomial trace $\frac14\operatorname{Tr}P_r(Q)$, with $Q=D^*D$, spectrum in fixed [0,B_D²], scalar polynomial real sup O(1+log d), degree r; Markov's inequality gives $||P_r'||_\infty\le C r²(1+\log d)$, and differentiation of trace by cyclicity yields $\operatorname{Tr}P_r'(Q)\partial_e Q$. The finite endpoint support of $\partial_e D$ and bounded D give fixed rank/norm of $\partial_e Q$ and bounded trace norm, hence this uniform all-field link derivative bound. No inverse on bad original fields.

At observation t, let good event be $\min_e|J_e(t)|\ge t/2$. Condition on the hidden field: $J_e=tZ_e+W_e$, so failure implies |W_e|≥t/2 at some e. The independent four-dimensional Gaussian tail gives $P(\mathrm{bad}_t)\le C V e^{-ct}$, for t≥1 uniformly hidden U. At good observation, a single-link conditional on any exterior has sphere density proportional to
```
 exp[T v·u + W(u)],  T=|J_e|≥t/2, |v|=1, ||∇ W||≤K_β .
```
Here W is prior log potential conditional on exterior, not Brownian W_t. On unit S³, for z=v·u, $\Delta z=-3z$, $|\nabla z|²=1-z²$. Haar/spherical IBP gives
```
 T E(1−z²) = 3E z−E ∇z·∇W ≤3+K_β sqrt(E(1−z²)).
```
By Young, $E(1-z²)\le6/T+K_β²/T²$. A fixed cap z≥1/2 has positive Haar mass, while z<0 contributes at most $C e^{-T/2+\pi K_β}$ after normalization since W oscillates by ≤πK_β. For $T\ge C(1+K_β²)$, this and the estimate on z≥0 give
```
 E||u−v||² ≤ C/T.                                       (5)
```
Entire compact sphere, all exteriors, including any convex interpolation of two W's. No global geodesic convexity requirement.

For exteriors differing only at f, interpolate their conditional prior log potentials. The difference H has Lipschitz constant ≤2K_β; differentiate the normalized conditional density, giving TV distance $\le\tfrac12\int_0^1 E_s|H-E_s H| ds\le C K_β/\sqrt T$, using (5) and chord-to-geodesic comparison $d_{S^3}(u,v)\le(\pi/2)||u-v||$. This distance is identically 0 outside the complete interaction graph. With uniform upper row degree Δ, choose
```
 t_+ = C_0 { β²+(1+K_β Δ)² }
```
large numerical C_0, so for t≥t_+ the row sum of influences is at most $\lambda(t)=\tfrac12(t_+/t)^{1/2}$. Consequently there is spatial Dobrushin comparison at every good observation, **on the true posterior** and with arbitrary held data. To recall the finite proof: for two boundary assignments on B and two stationary conditional laws on its complement, start independent draws and use coupled random-scan exact conditional resampling with maximal couplings. If n free links, discrepancy probabilities p_k on free links satisfy $p_{k+1}\le[(1-1/n)I+C/n]p_k+b/n$, $b_i=\sum_{j\in B}c_{ij}$, using telescoped changes of exteriors. Marginals stay stationary. Iterate (substochastic row sum≤1−(1−λ)/n); the limiting upper bound $(I-C)^{-1}b$ is priced by walks in the complete graph to B. Any walk from A to B has length at least graph distance D, so bound at A is $\lambda^D/(1-\lambda)$. Finite random scan uses no infinite-volume assumption. Therefore oscillation of held-B conditional mean of a mark F with support A is ≤$C||F||_\infty |A|\lambda^{\mathrm{dist}(A,B)}$, and for separated bounded F,G the actual posterior covariance obeys
```
 |Cov_t(F,G)| ≤ C ||F||∞||G||∞ |A_F| λ(t)^dist_graph(A_F,A_G)
```
on good observation. In the unconditional joint law for any t≥t_+, add $C||F||∞||G||∞ V e^{-ct}$ for the bad event.

For smooth local marks with polynomial sup/number of reads/per-link Lipschitz constants (the actual $q_{r,x}$ and fixed-degree prior source jets have those by R78), (5) also gives posterior variance bound $C (\sum_{e\in A_F}\operatorname{Lip}_e F)^2/t$. Indeed telescope from the deterministic product of v_e's and use global CS in (5), which holds conditionally for every exterior and hence for the posterior marginal; compare to F(v). The variance of each component of $Z_e$ is ≤C/t. Thus
```
 |Cov_t(F,Z_e)| ≤ poly(β)/t
```
uniformly on good for every e, independently of separation. For F,G with graph distance D_tot≥2 between complete reads, each e is at distance at least D_tot/2 (round down) from at least one support. Use the spatial bound for that factor, the t^-1 bound for the other. Integrating the absolute product of response coefficients over the terminal interval, using finite V and
```
 ∫_(t_+)^∞ t^-1 2^-D (t_+/t)^(D/2) dt = 2^(1−D)/D, D>0,
```
and the integrated bad Gaussian probability (both responses bounded by polynomial sup), gives
```
 E ∫_(t_+)^∞ Σ_e |Cov_t(F,Z_e)| |Cov_t(G,Z_e)| dt
 ≤ poly(β)[V·2^-D/D+V²e^(-c t_+)] .                   (6)
```
For graph distance ≥c times physical fine separation /r, D≥c d(x,y)/r minus fixed offsets. At existing far-reader window $d(x,y)\gg a^{-1/2}\operatorname{polylog}(1/a)^{-1}$ this is superpolynomial in N (also when d comparable to that window). All finite polynomial engineering/volume prices paid. It is a late information-time result, not a bound on the unobserved prior's mixing.

## 5. Actual compensated force noise along the same observation path

For any fixed smooth product-tangent vector field v(U), use Haar divergence and define $A_v=-\operatorname{div}_{\rm Haar}v-v\cdot\nabla L$ (minus the compensated original compressed score). Exact posterior Haar IBP at fixed J,t gives
```
 E_t A_v=E_t[(J−tZ)·DZ v],
 Cov_t(f,A_v)= E_t[v·∇ f]+ Cov_t(f,(J−tZ)·DZ v).        (7)
```
The second identity is the same IBP with f multiplying v. For $\sup_U||DZ v||\le L_v$ deterministic, conditional Jensen in the joint experiment, where $J-tZ=W_t$ is independent of hidden U, gives
```
 E exp(λ E_t A_v) ≤ E exp[λ W_t·DZ v] ≤ exp(λ²t L_v²/2).
```
No assumed Gaussian gauge law. This is a sub-Gaussian bound on the **posterior mean compensated score**, not on the full score or its covariance with a neutral scalar. It does not use the scalar-source approximation of a derivative of the posterior in place of the original force.

In particular use R84 field-adapted tree transport on a fixed deterministic spanning tree: $v_e(U)=Ad(P_x)^{-1}v_e^0$ at base x, with fixed root-frame vector $v_e^0$ and transport $P_x:x\to o$. Norm of derivative of the unit quaternion along the unit-generator tangent is $|v_e|=|v_e^0|$, so $L_v^2=\sum|v_e^0|²$. The divergence of this field is zero in product Haar: if own link e does not occur in the path from base x to root it is independent of that coordinate. If it does occur, it is the first incident edge of the simple path with transporter $P_x=P_y U_e^{-1}$ in the stored orientation (U_e maps y to x). Then $X_e^a v_e=[T_a,v_e]$, whose a-th component in the orthonormal Lie basis has zero inner product with T_a by invariance of the metric; sum over a is zero. Convert the R83/R84 half-normalized generators by a fixed factor if desired. Hence (7) bounds the actual tree-force posterior mean with squared L² ≤t||v^0||², and also its prior R84 polynomial bound by Jensen. For the physical scalar $M_f=a\sum_x f(ax)(q_{r,x}-E q_{r,x})$, R84's actual tree-direction derivative has squared L² $\le C a²\beta^{22}(\log\beta)^4||f||_\infty²||v^0||²$; its conditional expectation in (7) inherits this uniformly t. The remaining mixed covariance with measurement noise, even via conditional CS and global CS, costs $\sqrt{t\,\operatorname{Var}(M_f)}||v^0||$ without a spatial gain. No claim that the two terms separate for arbitrary observation-dependent directions. The identity illustrates the precise neutral conditional response still needed in the middle interval.

## 6. Actual physical angular reduction and outstanding estimate

Use the original complete H3 scalar/angular reduction in R61 [near_angular_window.md](near_angular_window.md) blob 42dd68ec970da91dcce4d638c9515416465b43cd and R78. Direct crossed loops, diagonal contact, anchor cubature already paid; the selected-mass normalized physical two-slot angular difference is $a^{-2}\sum_h C(h)\bar\psi(ah)+O(a²\beta^8)+$superpoly for fixed guarded smooth compact F. Here $\bar\psi$ has proper-hypercubic symmetry and jets through degree 3 vanish. At fixed P=Na or the owner's joint sequence, normalized DFT l1 of the sampled smooth compact relative test is bounded C_F: Poisson summation as in R61 on a full support of scale O(1/a), no expansion of its jets required. Fourier dominance of the early kernel and (4) therefore give the actual total early angular contribution ≤
```
 C_F a^-2 M_N [Vt_-⁴/β + Vt_-⁵ + (Vt_-⁴)²] .
```
For any fixed ε>0 choose $t_-=(a^{2+\epsilon}\beta/(M_N V))^{1/4}$, small enough for (4). It pays O_F(a^ε), since $\beta t_-\to0$ and $\beta V t_-^4\to0$. In particular at fixed P this is scale $a^{3/2+\epsilon/4}\beta^{1/64}$ (for $M_N=C\beta^{15/16}$), and on the stated joint sequence $V\asymp a^{-8}$ it is $a^{5/2+\epsilon/4}\beta^{1/64}$. The no-curvature bound (2) would replace β^{1/64} by β^{-15/64}. No assertion about fixed-away-from-zero t.

The entire terminal angular contribution from $C_{[t_+,\infty)}$ is also paid: on the R61 near cutoff $T_N=\lfloor a^{-1/2}\beta^{-15/64-\eta}\rfloor$, use PSD Fourier ≤M_N and the vanishing jets with the normalized DFT l1≤C(a T_N)^4 of the smooth radial cutoff, giving $O_F(\beta^{-4\eta})$. Outside that window (6) pays every power even after $a^{-6}$ and any fixed polynomial read prices. Thus on the same selected original strict-subpole history
```
 full angular defect = a^-2 Σ_h C_[t_-,t_+](h) barψ(ah)
 + O_F(a²β⁸+a^ε+β^-4η) + superpoly .                     (8)
```
The near part of this remaining kernel is likewise paid by Fourier ≤M_N; its far anisotropic angular shell or an integrated mixed-response estimate in (1) at middle observation times is still required. This is a finite polynomial-log upper-time window and a genuinely controlled initial window, not a solution of the original long covariance. In particular the observation likelihood becomes a gauge-breaking hidden-site spin coupling at intermediate strengths, and neutral short loops contain trivial representation components; no iteration of the early graph bound is valid once Vt⁴ is large. The late row uses the extra observation field, not available for the actual unobserved law. Replacing actual stabilities of different observation levels by a common Gaussian reference or applying scalar log-concavity theorems to all gauge exteriors would be invalid.

Latest donor PR268 `993dbd5078ed1b5cc6d88fca68bf5550301c2e6c`, `n1/research/openai_november_reproduction_20261201/overlap_physical_gates_20261205/b02_native_one_sided_clipped_odds_2142.md` blob 4f162b69e625ecd680e249b1c5e0b651e1b96636, retains actual heavy **overlap** clipped odds row, derives one-sided transport and leaves regular clipped comparison + moderate-loss event at m=c/N unpaid. No original Wilson negative strip or neutral mass mark transfer. Existing QCD assembled weighted common-window hypothesis remains absent; neither this stochastic localization nor R84's center-sector reduction supplies full tuned graded D10, joint Spin(4) and physical middle-scale covariance. No score, G register or other owner edit.
