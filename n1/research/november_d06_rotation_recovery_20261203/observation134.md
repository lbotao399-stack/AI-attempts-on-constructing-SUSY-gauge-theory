# R134: curvature-squared global early observation information for the actual Wilson gauge orbit channel

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, human operator Renko6626, native Dot research lane r134_observation_early, no Codex. Base `263cdb18d963d7c885aa9789471cc038b4e68388`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. This is a genuine uniform low-information-time supplier for the original positive reference/signed scalar projection, not a physical spectral gap or intermediate covariance closure.

**Inputs (actual, immutable blobs at the named base):** R84 `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1 (including actual fixed-plaquette moments of all fixed orders under the compressed law); R85 `actual_noise_localization.md` 5bfded6d3b6d93a0eddba199b4398323e53ac015 §§1–3 (actual quaternion observation, orbit leaves, prior curvature); R86 `sparse_orbit_localization.md` b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a (sparse observed collar and physical angular use); R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1 §§5–7 (orbit information under actual positive lift, transfer of bounded conditional variances NOT of tilted moments and physical early cost); R129 `lift_score129.md` ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671 §3 (actual held-lift entropy B_m=C(beta+1+A_m), selected and separately averaged masses); R133 `observation_hessian133.md` 3d25529a605e121e014d93266f109938d5c48ca5 §5 (already paid terminal bracket independently). R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 original bounded/superpoly signed and positive-lift comparison unchanged.

Write S for ANY deterministic subset of stored original fundamental links, s=|S|, N>4 (all equal periodic gauge periods), V=N^4, beta=4 log N on the original strict inner subpole, selected common real mass or separate admitted per-mass average. At information time t the actual observation on S is J_e=t U_e+W_e(t), as real unit-quaternion embedding; W_e independent N(0,t I_4). The true prior is the positive compressed representative mu_r or its native positive held lift mu_l, both gauge invariant. Original signed mass-source comparison is as in R87. The principal statement is the uniform improved orbit-channel information bound
```
 I(O;J), O=[U] the hidden gauge orbit
 <= C s [ t^4/beta^2 + t^4 exp(-c N) + exp(-c/t)]                  (1)
```
for all sufficiently small fixed numerical t>0, with NO condition s t^4 small. In particular for t<=c'/log(beta) with sufficiently small c' the two latter terms are bounded by C t^4/beta^2, hence I<=C s t^4/beta² in that whole small-time range. For this entropy computation one can first draw U and then independently and uniformly rotate all site gauges before producing J. Because the averaged likelihood depends on the hidden U only through O, the Markov chain U→O→J gives I(U;J)=I(O;J) for this averaged channel. Gauge invariance of the prior gives the same joint law of (O,J) as the literal original unaveraged channel, and hence the same conditional mean for every gauge-invariant f. No corresponding full raw field information bound is claimed for the unaveraged channel.

## 1. Condition the true radial data and pay rare large radii without a global good event

Write R_e=|J_e|, theta_e=J_e/R_e in S^3 (t>0 guarantees R_e>0 almost surely). Given the hidden field U and independent site gauge g, the law of R_e is the same native noncentral Gaussian norm for every unit drift g_x U_e g_y^-1, and is independent across e. Therefore the whole radius array R is independent of both U and g. Conditional on R, the direction law given U,g is product with density relative to product unit-quaternion Haar
```
 k_e(theta_e,u)=exp(R_e theta_e · u)/M(R_e),
 M(R_e)=int_{S^3} exp(R_e theta·u) dtheta.
```
The denominator is independent of either unit vector by rotational invariance. Let delta_e=k_e-1. Each delta has zero integral in either variable against Haar. Uniformly for R_e<=r0, a sufficiently small numerical constant, |delta_e|<=C_0 R_e and its first two geodesic derivatives in u are bounded by C_0 R_e times the appropriate speed or speed squared. Indeed M>=1 and derivative of exp(R theta·u) yields respectively R theta·u' and R theta·u'' + R²(theta·u')². We choose C_0>=1 fixed once for all.

For a fixed radius array let E={e in S:R_e<=r0}, B=S\E. The bad directions need not all be discarded as a rare event: use the exact conditional mutual information chain rule. Given U,g,R, directions on B are independent of the good directions with conditional densities bounded above by exp(2 R_e). Hence, given U,R and good directions (with gauges still mixed), the bad-direction density relative to uniform product Haar is bounded by prod_{e in B} exp(2 R_e). Relative entropy to this reference, and a fortiori conditional mutual information, costs <=2 sum_{e in B} R_e. Expectation over the true independent radii for t<=r0/2 costs C s exp(-c/t): R_e<=t+sqrt(t)|G| with standard real G in dimension four, and R_e>r0 implies |G|>r0/(2sqrt(t)); Gaussian tail with first moment gives the bound. This avoids any volume-sized probability of "all radii good". Also E R_e²=t²+4t<=5t for t<=1. We estimate the remaining I(O;theta_E|R) directly, using only good radii and no gauge conditioning at B endpoints.

## 2. Exact leafless polymer gas on the good observed graph

For fixed U,R, after averaging independent Haar site gauges, the output density on directions of E is
```
 R_U(theta_E)=int prod_{e=(x,y) in E} [1+delta_e(theta_e,g_x U_e g_y^-1)] dg .
```
Expand the product. If the selected undirected edge subset has a degree-one vertex, integrate its single site gauge factor and use the zero Haar mean; the term vanishes exactly. Other nonempty subsets split into vertex-disjoint connected subgraphs gamma without leaves. Define gamma's real activity w_gamma(U,theta)=integral prod_{e in gamma} delta_e dg on its vertices. Then
```
 R_U = sum_{pairwise vertex-disjoint polymer collections} prod_gamma w_gamma,
 |w_gamma| <= prod_{e in gamma} a_e, a_e=C_0 R_e                 
```
with a_e=0 on B if instead indexed on the full fixed graph S. The girth-four simple graph implies |gamma|>=4. "Leafless" allows bridges between cycles, not only simple polygons. On the bounded-degree line graph a connected edge subset of m edges through a given stored edge or vertex has at most C_1^m possibilities (a doubled spanning-tree traversal of length 2m suffices; degree uniformly bounded). This fact and all the following graph estimates hold on the literal periodic fine lattice uniformly in N,S.

For clarity here is an elementary absolutely convergent log expansion. Two polymers are incompatible, written gamma~eta, when sharing a site (including gamma=eta). For an ordered list gamma_1,...,gamma_j with repetitions allowed, let phi be the sum over all connected spanning subgraphs on the index set of the product of (-1) for each edge, edges allowed only for incompatible pairs; phi=1 for j=1. The exact connected-component expansion of prod_{i<k}(1-1_{gamma_i~gamma_k}) gives formally
```
 log R_U = sum_{j>=1} 1/j! sum_{gamma_1,...,gamma_j} phi(gamma_1,...,gamma_j) prod_i w_{gamma_i}.
                                                                    (2)
```
To justify absolute convergence, bound |phi| by the number of allowed spanning trees on the indexed list. Indeed fix a strict total order of allowed pair edges and partition connected spanning subgraphs by their Kruskal minimal spanning tree T. Subgraphs with prescribed T form the Boolean interval from T to T plus all off-tree edges later than each edge in their T-path. The alternating sum of signs on each such interval is zero unless no extra edges are allowed, when it is (-1)^(j-1). The absolute bound follows.

For any sufficiently small fixed b, the activities b^{|gamma|} satisfy
```
 sum_{eta~gamma} b^{|eta|} exp(|eta|) <= |gamma|.
```
This follows from the connected-set count, at most 2|gamma| anchor vertices and every polymer size>=4. Root the allowed spanning trees at a specified gamma; the tree generating function with root activity omitted is bounded by exp(|gamma|): for bounded depth it is recursively dominated by F_{n+1}(gamma)=exp(sum_{eta~gamma} b^{|eta|}F_n(eta)), F_0=1, and each F_n<=exp(|gamma|). The exponential generating coefficient of trees with j-1 labeled nonroot indices is 1/(j-1)! (decomposition into unordered rooted children verifies the recursion). The absolute sum over all finite labeled trees is its increasing depth limit. Consequently
```
 sum_{j>=1} 1/j! sum_{lists with union containing e} |phi| b^{m}
 <= sum_{gamma contains e} b^{|gamma|} exp(|gamma|) <= C (C_1 e b)^4,
 m=sum_i |gamma_i|.                                                 (3)
```
For the first inequality overcount by marking an occurrence with e, and use label symmetry to choose root index 1. This includes repeated copies. One can replace the anchor e by a site in the same way. Choose r0 so tiny that b0=C_0 r0 satisfies (3) even after multiplying b0 by exp(8). Then any fixed power of m, and a factor exp(c m) for small fixed c, can be inserted in the anchored weighted sums at b0. In particular we have finite uniform
```
 sum_{anchored lists} |phi|/j! m^k b0^{m-4} <= C_k,
 sum_{anchored lists,m>=N} |phi|/j! m^k b0^{m-4} <= C_k exp(-c N).
                                                                    (4)
```
All constants may depend on fixed r0. Uniform absolute convergence also holds when multiplying every activity by a complex scalar z of modulus slightly greater than one, using (3). The finite polymer partition is polynomial in z; its Taylor expansion by connected components equals exp of (2) around z=0 where Z(0)=1. Analytic identity and uniform convergence extend this equality to z=1; since activities real, the resulting log at z=1 is real, equals the actual log of the strictly positive direction likelihood. No large-volume limit or signed hidden partition is taken.

## 3. Whole cluster log difference has a curvature-SQUARED price

Let I be the fixed gauge link configuration with all links identity, used solely as a reference for the gauge-averaged observation law, NOT as a substitute physical prior. Every polymer activity and every log potential in (2) is a function only of its directions and is invariant under site gauge transformations of its hidden links (change Haar integration variables).

For a connected polymer gamma with n=|gamma|<N, choose an arbitrary deterministic spanning tree and gauge its edges to identity. The remaining chord holonomies H_j, possibly inverted according to stored orientation, are holonomies of corresponding fundamental cycles of length at most n. Since n<N each loop lifts to a closed path in Z^4 without a periodic winding. By successively swapping adjacent steps of different axes to put steps in coordinate order, then canceling adjacent inverse steps in each axis, its holonomy is a product of at most n² elementary plaquette holonomies transported to the root, or inverses thereof. Each swap inserts a plaquette based on the actual traversed four edges; conjugation by the common prefix gives the transported insertion. This proof is valid for arbitrary compact links and does not invoke an abelian Stokes identity. Thus, with d the bi-invariant S^3 geodesic angle,
```
 D_gamma(U)=sum_j d(H_j,I) <= sum of at most n^3 elementary plaquette angles
```
(with repetitions). The angles d(P,I)<= (pi/2)||P-I|| and ||P-I||²=2(1-tr_2 P/2). Actual R84 §1 gives E (1-tr_2 P/2)^2<=C beta^-2 uniformly all fixed P, all its translates and orientations. Consequently, by triangle inequality in L4, with no independence of plaquettes,
```
 ||D_gamma||_{L4(mu_r)} <= C n^3/sqrt(beta).
```
The same applies under mu_l by the actual native lift comparison in R87 §§3,6 and R78: a bounded single-plaquette second moment differs superpolynomially; the L4 triangle estimate itself never compares a growing observable by unbounded TV. This holds uniformly on all admitted masses before selection.

One gain beyond the mere Lipschitz curvature estimate is essential. With all tree links I, w_gamma as a function of the chord H_j is invariant under simultaneous conjugation of every H_j by any SU(2) element, since constant site gauge transformations preserve the tree identities and Haar integrals. At the point all H_j=I its differential is necessarily zero: the differential is a real linear functional on the direct sum of adjoints, and each imaginary quaternion vector can be sent to its negative by conjugation by a perpendicular unit imaginary quaternion. Testing one chord at a time proves each linear functional zero. For arbitrary H_j choose a shortest geodesic from I to H_j (including an arbitrary choice at -I) and use the actual product second derivative bound from §1. At each parameter value, differentiating the activity under its compact Haar integral gives
```
 |d²/dv² w_gamma(H_1(v),...,H_q(v))|
 <= C (prod_{e in gamma} a_e) (sum_j d(H_j,I))² ,
```
after enlarging the fixed C_0 in a_e to cover both differentiated and undifferentiated factors. Terms with two different chord derivatives and a repeated second derivative together have exactly this sum-of-speeds-square price. Tree factors never vary. Taylor about the flat chord point therefore gives
```
 sup_theta |w_gamma(U)-w_gamma(I)|
 <= C prod a_e D_gamma(U)²,
 ||sup_theta |w_gamma(U)-w_gamma(I)||_{L²(mu)}
 <= C n^6 beta^-1 prod a_e.                                         (5)
```
This is the use of actual gauge symmetry giving *two* powers of curvature in information. For n>=N fall back to 2 prod a_e with no contractibility claim.

Put Delta(theta)=log R_U(theta)-log R_I(theta). For a cluster list in (2), telescope the products of activities between U and I, invoking (5) for each factor and the basic prod a bound for every other factor. The resulting sup potential-difference L²(mu) bound at fixed good radii is
```
 C [m^7/beta + m 1_{m>=N}] prod_i prod_{f in gamma_i} a_f .
```
This also covers clusters of total length m>=N in which all factors separately short; the crude tail is harmless. If a cluster contains e, choose the first occurrence gamma_i with e and four distinct stored edges from that polymer by a fixed deterministic ordering (exists since leafless girth-four). These choices depend only on the indexed cluster graph, not on U or R. Use a_f<=b0 for the other m-4 factors, including repeats. Since radii are independent of U and of one another, and E a_f²<=C t for all f with the mask a_f=C_0R_f 1_{f in E},
```
 ||prod_i prod_{f in gamma_i} a_f||_{L²(R)} <= C t² b0^{m-4}.
```
The same bound for the combined difference in L²(mu×R) follows from independence and uniform (5). For osc_e Delta (sup difference under varying just direction e), only cluster lists containing e contribute and the osc is at most twice the sup of each cluster difference. A bad e contributes zero. Minkowski and the absolutely summable anchored estimates (4) yield
```
 ||osc_e Delta||_{L²(mu×R)} <= C t² [ beta^-1 + exp(-c N) ] .          (6)
```
The expectation here includes the random set E via the zero masks; no rare global denominator or condition s t^4<=constant. The quadratic curvature cancellation (5) rather than a chord Lipschitz difference is precisely what gives beta^-2 in the squared result.

## 4. True output entropy bound with a finite high-temperature variance estimate

At each fixed U,R consider the same direction law interpolations pi_u proportional to exp[(1-u)log R_I + u log R_U], 0<=u<=1, relative to product Haar on the good directions. Their exact log interactions are the absolutely convergent list potentials (2). The sup norm of each is bounded by |phi|/j! b0^m after combining the two endpoints. For distinct direction coordinates e,f define
```
 C_{ef}=4 sum_{cluster union contains e,f} |phi|/j! b0^m ; C_{ee}=0.
```
Changing only f in the exterior of e changes the conditional log density before normalization by oscillation <=4 sum cluster sup norms; the conditional total variation distance is then <= that oscillation. To verify this last inequality, interpolate the two conditional log densities by a linear interpolation and integrate the derivative of conditional probabilities (covariance with the log difference); covariance against an indicator is bounded by the difference's oscillation. By (3), the symmetric nonnegative matrix C has row sums <=4 sum_{clusters containing e} m |phi| b0^m/j! <=1/2 when r0 is chosen small enough (the anchored sum tends to zero after reducing b0; bound with a fixed larger b). This is a deterministic uniform influence matrix for all u,U,R, on the OUTPUT direction law, not on the original gauge prior.

For completeness, the following finite conditional argument gives the required variance inequality without an imported infinite-volume functional inequality. For any revealed prefix of coordinates, fix its data and compare the conditional laws on the unrevealed set for two values at the next coordinate i. Couple random-scan exact conditional resampling of all remaining coordinates, starting with stationary marginals. The coupled discrepancy probability vector p satisfies the recursion p' <=[(1-1/n_c)I+C_sub/n_c]p+b/n_c where n_c is the number of remaining coordinates and b_j=C_{ji}; this follows by telescoping exterior differences and maximal coupling. Iterate; row sum<=1−1/(2 n_c) ensures limiting upper discrepancy bounded by (I−C_sub)^-1 b. Since C is symmetric and nonnegative the same bound is dominated by the corresponding full inverse Neumann walks. For any bounded function G, comparing expectations using telescoped single-coordinate changes then bounds the range of its conditional expectation as i varies by
```
 d_i <= osc_i G + sum_{remaining j} osc_j G [(I−C_sub)^-1 b]_j
     <= [(I−C)^-1 osc G]_i .
```
For zero remaining sites use only the first term. The Doob martingale for revealing all good directions has orthogonal increments whose conditional variance is bounded by d_i². Thus
```
 Var_{pi_u}(G) <= ||(I−C)^-1 osc G||_2² <= 4 sum_e (osc_e G)².         (7)
```
The final norm uses symmetry and the row bound, so there is no factor s. Coupling here only derives a finite conditional estimate and does not purport to run a dynamics on the hidden gauge measure.

Since R_U and R_I are normalized positive output likelihoods, φ(u)=log int exp(log R_I+u Delta) has φ(0)=φ(1)=0. At fixed finite cutoff all direction densities bounded strictly positive; differentiation gives φ'=E_pi_u Delta, φ''=Var_pi_u Delta. The exact entropy is D(R_U||R_I)=φ'(1)=int_0^1 u φ''(u)du. Apply (7) and (6) and then average U,R:
```
 E_{U,R} D(R_U||R_I) <= C s t^4 [ beta^-2+exp(-c N)] .
```
For each fixed R, the average of D(R_U||reference R_I) equals I(O;theta_E|R)+D(E_U R_U||R_I); the latter is nonnegative. Combine with §1 to obtain (1). The small-t consequence follows by taking c' sufficiently small (depending only on the Gaussian tail constant), since t^-4 exp(-c/t)<=C beta^-2 on 0<t<=c'/log beta for large beta. This argument does not require a uniform near-flat gauge chart for the full sampled field nor replace the actual weak plaquette moment by independence. The reference flat orbit is an output entropy reference only.

## 5. Consequence for the original actual scalar source projection and physical early window

Apply (1) to the genuine gauge-invariant positive held-lift law mu_l and each fixed mass, then use R129 lift_score129 §3's actual entropic inequality
```
 ||E_nu q_l - E_mu_l q_l||_2² <= C (beta+1+A_m)( D(nu||mu_l)+eps_sp ).
```
R87 §6 proves that the posterior of the gauge-averaged channel has the same mean for every invariant q_l as the literal noisy observation, and transfers only these **bounded conditional variances** to the compressed positive representative mu_r, with superpolynomial error; it does not transfer an extensive exponential moment by TV. Consequently for each mass and deterministic S
```
 sum_x Var_r(E[q_r,x | J_S(t)])
 <= C (beta+1+A_m) s [t^4/beta² + t^4 exp(-cN)+exp(-c/t)] + sp.
```
The term eps_sp remains superpoly even after fixed powers of volume or A_m (R87 gives its finite upper bound C V beta²). At the actual R96/R129 refined positive-fraction common selection A_m=O(beta^(1/3)), the early projection trace is <=C s t^4/beta+sp for t<=c'/log beta. In the separate per-mass average E A_m=O(beta^(4/3)), the corresponding coefficient is O(beta^-2/3). No assertion about a mass-mixture posterior or prescribed Ward mass. In comparison R87's E t projection trace cost O(beta² s t^4), already improved by R129 to O(beta s t^4) at selected mass and O(beta^(4/3) s t^4) at averaged mass; this proof gains a further beta^-2 at both.

For R86/R87's genuinely sparse collar where s is the number of actual observed retained links, average the translated/reflected grids as before. The Fourier kernel estimate of R87 §7 then bounds the H3 early angular cost at selected mass by
```
 C_F a^-2 P^-4 s t^4/beta + sp,
```
and after separate mass average by C_F a^-2 P^-4 s beta^-2/3 t^4+sp, since the Fourier positivity and test sup estimate used there are unchanged. Select any fixed 0<epsilon<2:
```
 t_ent_selected=(a^(2+epsilon) P^4 beta / s)^(1/4),
 t_ent_average =(a^(2+epsilon) P^4 beta^(2/3) / s)^(1/4).
```
On the literal fixed-P or original joint P~a^-1 collars s≈V poly(beta)/ell with ell≈a^-1/2 times inverse polylog (R87 §7), these times tend polynomially to zero and hence lie in t<=c'/log beta. Both early physical errors are O_F(a^epsilon)+sp. This enlarges each R129-improved endpoint by beta^1/2; compared with R87's original beta² coefficient selected gain is beta^3/4. It leaves the same a-power and the actual late sector R133 unaffected. It does not settle O(1) through O(beta log² beta) information times, long scalar covariance, collective low transfer energy, tuning, D10 or full D06. The precise advance is the actual ambient-volume-free information price per observed link and **two curvature powers** beyond the leading cycle-sparsity mechanism, even for s t^4≫1.

The finite checks accompanying this argument are deliberately not claimed as formal verification of the analytic Mayer convergence, quaternion differentiation, mutual information chain rule or martingale estimate; they check the underlying combinatorics/gauge cancellation/weighted inequalities at their stated finite scopes.

**Author replay receipt (2026-12-10 UTC).** Ran from actual cloud workspace `python -I -B r134_research/verify_observation134.py` (exit zero, seven actual immutable original input blobs; 772 connected incompatibility graphs / 8,136 Kruskal intervals / 19,755 connected subgraphs, six exact formal Mayer coefficients including repeated polymer, nine tangent conjugations and nine degree-two-per-site Haar-exact cyclic derivative cancellations, 128 lifted closed words / 6,021 exact rational quaternion plaquette swaps and 256 repeated-factor radius controls). Ran `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean -t0 -DwarningAsError=true ../../r134_research/Observation134.lean` (exit zero, six finite helper declarations `alternatingBoolean`, `conjI`, `conjJ`, `noInvariantTangent`, `restProduct`, `fourExtraction`; all axioms precisely propext, Classical.choice, Quot.sound, no sorryAx). The finite checker and Lean helper independently verify the finite Kruskal sign cancellation, actual quaternion half-turn/tangent and word algebra, and elementary repeated-radius extraction, not the full analytic entropy bound. Native Dot independent reviewer r134_early_review approved the preceding mathematical text at SHA 8434a4401c852b05745128573a0cd92484ba8ab3; see `observation_review134.md` and its separate exact script.
