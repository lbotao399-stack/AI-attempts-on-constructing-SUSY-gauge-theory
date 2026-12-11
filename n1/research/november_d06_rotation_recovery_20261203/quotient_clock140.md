# R140 — actual scalar Hodge clock passes to the adjoint quotient and to a local decoded drift

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, human Renko6626, native Dot parent; separate AI math/source review requested. Input 27e66e3147c7379dac62f9bb0037f03b7ad151bb; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Original all-AP strict inner mass strip, native admitted tilings sqrt(beta)<=L<=2sqrt(beta), N/L even, beta=4 log N/K (active K=1), both fixed-P and joint P~sqrt N calendars a=P/N. No change of Wilson action, physical transfer, original contacts, route, G, score or D10. No Codex.

**New actual result.** The R139 direct Hodge slow covariance and its genuine fast quartic coefficient can be transferred, at the original physical error price, to the **reversible Markov diffusion of the true adjoint-link marginal**. Furthermore its entire bounded-source heat-history functional on the relevant stochastic clocks can be evaluated using a **genuinely local center-blind drift** on that quotient, starting in the actual marginal, without its induced nonlocal quotient force. The comparison uses the R104 six-face decoder with native exp(-6 beta) rare mass, not the weaker R84 halftrace-positive chart. It is a path relative-entropy estimate with actual stationary reference, so there is no exponential growth e^(C beta t), no uniform quotient Hessian/gap assumption and no need to compare stationary Gibbs measures of a different local potential. The local decoded process is not asserted stationary/reversible in the actual marginal. The neutral adjoint slow spectrum and angular weight still need proof.

## 1. The actual six-face drift discrepancy in the gap-matched prior

Native source pins in the D06 directory: R104 `local_center_decoder_candidate.md` fee7d7d66e272429b4f7a2557150679673f9e5ca (3),(4),(6)–(9); `local_center_decoder_six_addendum.md` 53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff §§1–4 (10), independent `local_center_decoder_six_review.md` e102bada4dee5e016d8f5d53238461de33282925; R84 `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 (7); R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §3, `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 (5); R135 `capped_source_trace135.md` 754a39db6bee776b6476764634c341c3329efa33 §1, actual R138 `shell138.md` 6bf754a651082b9ff57b44d850b4f1259549b767 §§4–5 and R139 `hodge139.md` 7951a9720f66e1c92a2437038609ba90fe35262b (1)–(6). Historical native PR53 `critical_mass_subpole_signed_chessboard.md` f2f17d338387bba7ef075c905fcffe116fae9151 and `critical_mass_all_ap_reflection.md` be98d82487246de323997d672db2f502a037ea08 at 548321c0d44bf166c895ad11d69bf25978425a54. The scalar q is the actual centered raw gap-matched mass mark q_x=∂_(mass_x) F_c−E q_x. It is exactly gauge/center blind because all fermion transports are adjoint; bound |q_x|<=C (R134 and R135). Use this per mass, not a mass-mixture.

Let M=(SU(2))^E, E=4V stored links, V=N^4, with product round metric as in R138. Let π map every link to its adjoint; Q=(SO(3))^E with the local-isometry metric inherited from M. Product Haar normalizations push forward. The actual positive gap-matched prior μ_c has log density
```
   L_c(U) = β Σ_p c_p(U) + F_c(U) + constant,   c_p=Tr_f U_p/2.
```
F_c is the original R134 compact unlifted-operator smoothing, exactly center blind and finite-read R=O(β² logβ); it is not the prior log with a new fermion operator. Write ν=π_* μ_c (exact marginal), and its log density
```
   L_ad(Y)= F_c(Y)+log[2^(-|E|) Σ_z exp(β Σ_p c_p(z U))] + constant.
```
Local common lift U, sum over every stored-link center sign z. Smooth, positive at each finite N; as an operator it may be nonlocal. In a fixed left or right orthonormal Lie frame inherited through the covering, differentiation of the finite sum gives S_ad=∇ L_ad=E_μc[S|Y], S=∇ L_c; no derivative of a sign convention or log of a signed conditional.

Use the **six-face** deterministic R104 local decoder c_dec,p, not just the R84 even function of a single trace. Its fixed-radius target guard detects any differing lift by a six-face closed-sign witness; arbitrary-orientation actual full-stiffness fixed cluster exponential moment (R104 (10)) gives error exp(-6β) up to polynomial β. The decoder is smooth center blind and invariant under gauge/proper lattice symmetries, local fixed guard. It agrees with the actual c_p including all fixed jets on the actual open good event. The R104 six-face bound initially applies to μ_r; it applies to μ_c with the SAME exponent because both are normalized positive representatives superpolynomially close to original signed gauge law (R134 §3); tests of fixed order decoder derivatives have polynomial β sup and the original fixed-cluster exponential moment has fixed-polynomial N sup. No conditional density TV divided by a small event. No assumption that all plaquettes are in one smooth chart or that arbitrary configurations have consistent local lifts. Set
```
   L_dec(Y)= β Σ_p c_dec,p(Y) + F_c(Y)
```
as a smooth finite-range expression on Q only. It is not an assumed log density of ν or a new equilibrium Gibbs probability. In a single-link derivative only fixed many decoded plaquette guards enter the gauge difference, so R104 strengthened (7) gives
```
   E_μc ||S−S_dec∘π||² <= C V poly(β) exp(-6β)+sp
       =: b_N,                                             (1)
```
where S_dec=∇ L_dec. The norm is on the actual entire link tangent product, with the displayed V (sum over 4V links and fixed colors); price uniform per mass. Summing the per-link sp errors into b_N is harmless. The exact conditional Hilbert projection and Jensen yield
```
   E_μc ||S−S_ad∘π||² <= b_N,
   E_ν ||S_ad−S_dec||² <= b_N.                              (2)
```
The center-sensitive score variance is thus paid without using a pointwise bound on the induced nonlocal center covariance. Conditional expectations are on the true strictly positive μ_c, never on the signed law.

## 2. Three genuine clocks with the same diffusion tensor; path entropy

Use generator G=Δ+∇L·∇, H=−G (R138 H0=d*_μ d with exactly these metric constants). At each fixed N all three drifts S on M, S_ad on Q, S_dec on Q are smooth finite vector fields on compact connected manifolds. If a fixed metric or Lie convention uses a common constant in Δ, rescale clocks and the factor below consistently; no cutoff-dependent factor. Use Brownian normalization sqrt(2) so quadratic variation is 2 times the metric; in local coordinates the common metric Brownian drift is identical. Start X under exactly μ_c (stationary for G_c); start Y_ad under exactly ν (stationary for G_ad); Y_dec also under exactly ν but evolve with G_dec, not declared stationary.

For a direct rigorous comparison on the same manifold M, lift the smooth drifts on Q by the local isometric covering π, and start these two lifted diffusions with exactly μ_c as the common initial law. Their projected processes have the laws of Y_ad and Y_dec starting at ν (lifting a local-isometry Laplacian plus pullback drift agrees on every smooth quotient test; compact diffusion martingale problem unique). Initial lifted Y_ad need not be stationary as a fundamental-link process, but its projection is. No selection of a deterministic (possibly discontinuous) lift is made.

Compare the path measures over [0,t] to the original stationary X. Girsanov for two smooth bounded drifts with common nondegenerate Brownian covariance 2 gives
```
    KL(P_c || P_lift) = (1/4) E_(P_c) ∫_0^t ||S(X_s)−S_lift(X_s)||² ds
                     <= t b_N/4 .                          (3)
```
For clarity this is the forward relative entropy **under the original stationary reference**, not the reverse under a proposed new equilibrium. On a compact finite product at every fixed N the drift differences have finite sup, so Novikov holds for every finite t (we do NOT use its bound for the quantitative estimate). The intrinsic Girsanov formula can be obtained using the orthonormal global left-invariant frame at each link: same Stratonovich Brownian vector fields, inverse noise map (1/sqrt 2) times drift difference. The log density ratio is martingale term of mean zero under P_c plus half its quadratic variation; same initial law has no entropy cost. Stationarity supplies (1),(2) at each s. For the quotient comparison ad vs dec do the same directly on Q under true stationary ν and second inequality (2). Applying contraction of relative entropy under the projection of the whole trajectory and Pinsker gives all three pairwise total-variation distances of the **projected paths** at most
```
     C sqrt(t b_N) = poly(β) sqrt(t V) exp(-3β)+sp        (t<=N^B fixed B).   (4)
```
Here TV in probability convention sup_A difference; arbitrary bounded test expectation difference <=2||test||∞ TV. All powers of fixed polynomial t and V in sp can be absorbed and its square root still superpolynomially small. We also obtain the same bound for expectation of any bounded functional of the projected path over that interval; no gradient or Lipschitz constant of the functional, no factor number of time sampling points. No independent centers at distinct clocks, no arbitrary-vector symmetry of original H0, no assumption of stationary ν for G_dec. If desired compare only μ_c trajectories for two-time original q_x source reads; q is a true quotient function. No statement about the original OS transfer (X,T of R138); H0 and these times are entirely stochastic.

## 3. True heat covariance, sharp slow projector, and the R139 quartic coefficient

Write C_f(h)=E_μc q_0 q_h = E_ν q_0 q_h (already centered in this common one-time law). Original H0 on M and genuine quotient H_ad on Q are positive reversible selfadjoint on L²(μ_c), L²(ν) respectively. Each common heat covariance is
```
    C_c(t,h)=<q_0,e^-tH0 q_h>_μc,
    C_ad(t,h)=<q_0,e^-tH_ad q_h>_ν .
```
Also define the actual nonstationary local decoded path reading C_dec(t,h)=E_(ν,G_dec)[q_0(Y_0) q_h(Y_t)]. Its first variable is centered in ν; don't assume stationarity at the final time or symmetry at two exchanged clock directions. By (4) and the uniform true bounded marks,
```
    sup_h |C_c(t,h)−C_ad(t,h)|,  sup_h |C_ad(t,h)−C_dec(t,h)|
         <= C poly(β) sqrt(t V) exp(-3β)+sp.                (5)
```
Unlike a coupling of two equal-time center replicas, this controls the actual full stochastic history measure. The stationary true quotient diffusion has the complete same translation/proper-cube covariance, as does the decoded process with invariant initial ν. The decoded heat reader need not be PSD or selfadjoint in ν. Do NOT introduce a spectral projection of H_dec in L²(ν), or replace original G_c by a reversible law e^(L_dec) without a separate partition/measure proof.

For the **true** quotient we may compare the R139 sharp low-filtered covariance as well. For each chosen r,t,Λ= B_p log N/t in hodge139, put
```
     G^ad_x=e^(-t H_ad/2) 1_(0,Λ](H_ad) q_x.
```
The two generators are positive and constants have zero q weight by centering, so in each heat covariance the omitted high-frequency piece is bounded pointwise by exp(-tΛ)||q_0||₂||q_h||₂. Use the same Λ, pay this by any desired N^-p. Thus C^slow_c(h) and C^slow_ad(h) differ by (5) plus N^-p. This is a comparison of **these actual q source heat/slow covariances**, not a comparison of the spectra on arbitrary Hilbert spaces or a correspondence of every eigenmode. The q Fourier variance Ĉ_f(k) is exactly identical for the two stationary measures at t=0, and their first Dirichlet forms of a quotient q are also identical: ∫_M||d(f∘π)||² dμ_c=∫_Q||df||² dν by local isometry. Hence R139's actual Fourier gradient cap Dβ=(1+logβ)^4 and selected/centered mass variance envelope survive exactly. The quotient induced Hodge Hessian remains nonlocal; we have not imposed pointwise finite range or borrowed R138's locality directly for its generator.

For compact physical angular pairing a^-2 Σ_h ..., #h<=C a^-4 on the physical guard; for the R139 quartic coefficient a² Σ_h χ(h/r) H4(h) K(h), |H4(h)|<=C r^4 and #<=Cr^4, so its error is <=C a² r^8 sup error <=C a^-6 sup error when ar<=1. In both cases the uniform full physical price is
```
      C_F a^-6 poly(β) sqrt(t V) exp(-3β)+sp.              (6)
```
All R139 clocks have t≲N² and a^-1≤C N (fixed P worst). Since V=N⁴ and beta=4 log N/K, this is O_F(polyβ N^(9-12/K))+sp, in particular O_F(polyβ N^-3) at K=1. More generally keep (6) on other admissible clocks/calendars. On each selected/averaged or all-strict-mass set the previous corresponding bounds remain; average only after centering individually. The constant can depend on fixed guard. No attempt to bound noncompact physical-volume support uniformly except the prior fixed compact tests.

Therefore the complete R139 positive q angular **slow** functional and its actual scalar κ from the removed covariance can now be expressed using the stationary SO(3) **true marginal** slow G^ad and its true heat complement K^ad=C_f−Cov(G^ad_0,G^ad_h), with o(1) extra physical error. K^ad need not have the same pointwise fast locality; its physical reading follows from comparison. Alternatively evaluate both slow and fast coefficients to the same o(1) physical accuracy with the local decoded drift heat C_dec and K_dec=C_f−C_dec (high stop negligible); this latter expression is a path reading only, not a spectral decomposition in a new law. The decoded local drift and original q insertions have fixed-read center-blind dependence and its evolution is ordinary finite-range diffusion. The true slow projection, covariance, and quartic coefficient themselves need not be local. Prior original signed transfer applies only to the complete bounded raw q angular answer with its original contacts/domain, never a stochastic diffusion of a signed measure. No physical cutoff transport, center-blind Gibbs normalization or true low spectral gap is asserted.

## 4. No amplified finite-difference error for the actual two mass-release probes

The R140 independent Hodge lane hodge140.md supplies a two-profile finite real mass-release experiment for the actual quartic fast coefficient. It can be evaluated with the very same local decoded drift without paying a factor epsilon^-1 on (4).

At the same homogeneous positive reference let h be a real unit Fourier cosine profile at a nonzero generic physical momentum, g_h=Σ_x h_x q_x centered in the reference and bounded O(sqrt V). Prepare the actual gap-matched positive polynomial prior with inhomogeneous mass perturbation epsilon h, then **release to the base homogeneous drift**. This initial law only changes F_c, exactly center blind, so its density ratio ρ_epsilon with respect to μ_c is exactly a function on the quotient. Use the same ratio to prepare the initial quotient distribution. Not a perturbed physical signed law or a claim that the nonconstant profile meets the native subpole theorem. The actual uncentered base mass derivative has sup <=C (R134/R135); its mean is spatially constant at this homogeneous reference and Σ_x h_x=0, so its normalized direction equals the centered one exactly. This pointwise bound and joint mass Hessian O(polyβ) on the small polynomial profile neighborhood imply
```
  |F_c(m+epsilon h)-F_c(m)| <= C epsilon sqrt V + C polyβ epsilon²,
  ||(ρ_epsilon−1)/epsilon||∞ <= C sqrt V
```
for epsilon=N^-9, since the partition ratio is the expectation of the bounded exponential and epsilon sqrt V=o(1). These bounds need not identify the entire perturbed equilibrium at finite physical precision. Together with the actual g_h bound they imply the finite response is the bounded projected-path functional
```
 R_h(t;epsilon) =
  [E_(perturbed init,G_base) g_h(Y_t) − E_(base init,G_base) g_h(Y_t)]/epsilon
  = E_(base path)[ ((ρ_epsilon(Y_0)−1)/epsilon) g_h(Y_t) ] .
```
This works also for G_dec, which is not stationary in the base initial marginal: subtract its OWN base-initial reading before dividing. On the homogeneous original stationary positive path this is precisely the response used in hodge140's two-profile formula. Its path test sup is O(V), **not** O(V/epsilon); the centered likelihood ratio is used as one test, not two separately approximated path expectations. By (4) the response comparison among genuine and decoded clocks, after its actual a^-2 price, is bounded by C a^-2 V polyβ sqrt(t V)exp(-3β)+sp, again O(polyβ N^-3) for t<=N²,K=1. The same holds for a difference of response at s,t and the two axial/diagonal real profiles (fixed nonzero limiting physical wave number). This is a source-specific way to compute the required response using local adjoint dynamics and actual initial marginal; it is not a proof those two responses coincide or a practical simulation accuracy claim.

**Next genuine task:** exploit this explicit same-history local adjoint drift or the true quotient law to control the neutral slow spectrum/actual quartic coefficient. The path comparison eliminates hidden center-force innovations even over mesoscopic diffusive clocks, but not the neutral adjoint covariance. Neither the genuine quotient nor the decoded evolved distribution is a free Gaussian lower-scale regulator or a new Wilson physical transfer. No route/score change.

Finite Lean/exact checks record conditional Hilbert variance split, path-price arithmetic, generator projection/heat stop and physical scaling; actual compact diffusion Girsanov/measure estimates are an analytic argument requiring independent review, not formally proved wholesale in Lean.
