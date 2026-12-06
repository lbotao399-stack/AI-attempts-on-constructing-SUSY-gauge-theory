# Actual staple-centered force carrier and physical removal of the weak-staple sector

D06 Issue #300 / PR #303 input acc7eec1acc42b85233692a9fc35fd480a5e9d58, human Renko6626, native Astra astra_measure, independent counterexample. Same original signed physical AP strict-subpole law as scalar_transverse_force.md, fixed P=Na, β=4logN/K, margin −b/β≤m≤0, PR53 pin 548321c0d44bf166c895ad11d69bf25978425a54. No E10 expansion. Improves local coefficient and mean-force prices, actual inverse-spacing power for removal of small-staple part K<2 (standard K=1). No bound remaining strong-staple long covariance or D06.

## Improved product-Haar inverse derivatives

f_x=q^n_x and Haar Poisson u_x of scalar_transverse_force.md (4), n=ceil β³, S=O(β(n+1)), complete read E_x size M=O(n⁴), grouped ∂^j f≤C_j S n^j. V_e=∇_e u_x. Unit imaginary quaternion generators one-link Haar Laplacian unit round S³, Ricci≥0. For bounded g, variance derivative d/ds H_s[(H_(t-s)g)^2]=2H_s |∇H_(t-s)g|² and Bochner |∇H_t g|²≤H_s |∇H_(t-s)g|² yield ||∇H_t g||∞≤C||g||∞ t^-1/2, 0<t≤1. Other link heats commute and contract. Invariant derivatives commute bi-invariant heat; split t/2 to apply twice, ||∂_e^a ∂_e^b P_t f||∞≤CS/t. For t≥1 single-link derivative kernel L1≤Ce^-3t prior Peter–Weyl. Integrate ∂u, second derivative use C n²S on [0,n^-2], CS/t up to1 and exponential tail. Thus
||V_e||∞≤CS, ||∂_e V_e||∞≤CS(1+log(2+n)). (1)
Own-link derivative only, no M factor. Prior u gauge invariant local, auxiliary Haar inverse not actual dynamics.

## Exact six-staple exterior and native signed moment

Forward e=(z,z+μ): six distinct incident fundamental plaquettes each U_e once for large N. q_p=〈U_e,K_p〉 real quaternion inner product by inverse/cyclic trace if reversed; K_p unit quaternion of other3 edges, independent U_e and transforms g_z K_p g_(z+μ)^-1. K_e=sum K_p, s_e=|K_e|≤6, v_e=K_e/s_e for s>0. x_e=〈U_e,v_e〉. I_e=Σ_(p∋e)(1−q_p). Exact
I_e=6−〈U_e,K_e〉=(6−s_e)+s_e(1−x_e),
I_e≥6−s_e, I_e≥s_e(1−x_e),
|U_e−v_e|²=2(1−x_e), |∇_e E|=s_e sqrt(1−x_e²).
Tangent frame t_a U_e orthonormal. s=0 first energy/force equalities in K form valid. All staples exterior.

All six faces share μ; quantize with μ as time: six-face roster temporal. PR53 n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md @5884e998 (3),(4) gives simultaneous arbitrary temporal half-coupling signed normalized bound (2^{3/2})^k, relative electric convolution and Hölder same trace. k=6 signed exp(β I_e/2)≤2^9. Rotating matching AP seam or allAP critical_mass_all_ap_reflection.md, spatial AP signs unitary shifts. All16 seams common no-mark and strict-subpole gapped positive lift comparison; normalized signed gauge law and actual physical absolute measure differ superpoly across seams by rare/comass and CT, including exp(6β) observable sup. Consequently original absolute λ_T=|p_T|e^-βE dU/Z_T (total1+O(e^-cβ²)) or positive lift has
E_|signed| exp(β I_e/2)≤C, E_|signed| (β I_e)^j≤C_j, λ_T(s_e<τ)≤C exp[−β(6−τ)/2]. (2)
Uniform fixed j, e and admitted m. Markov inequality used only after absolute or positive-lift transfer, not signed event measure. One quantization for whole roster, not union of six independent laws.

## Force-noise center subtraction

τ=β^-1. Choose smooth scalar 0≤χ_β≤1, χ=0 at s≤τ/2,1 at s≥τ.
Vbar_e=χ(s_e) V_e(U with U_e replaced by v_e), zero where χ=0,
R_x^sharp=Σ_e χ(s_e)[V_e(U)−V_e(U_e←v_e)]·F_e^n(U).
Complete reads include E_x, staples, prior force matrix halo O(n), support radius Cn. Covariant by K_e transformation, χ scalar smooth near s=0. Vbar independent U_e exactly, own divergence0, no other-link derivative needed despite τ^-1. Undivided link identity scalar_transverse_force.md (3) gives Vbar·F^n null against spectator independent e all polynomial prices (rank24 rare comass), no density or Pf at reset. Fieldwise
R_x−R_x^sharp=Σ_e Vbar_e·F_e^n + W_x, W_x=Σ_e (1−χ(s_e))V_e·F_e^n. (3)
R^sharp,W gauge invariant. F^n remains exactly transverse; modified coefficient NOT claimed transverse after per-link centering. Equivalent prior transverse carrier with separated prices.

On χ support s>τ/2 arc θ=acos x≤C sqrt(1−x). (1) gives ||V−V*||≤CS log(2+n) sqrt(1−x). Without inverse s loss:
χ |(V−V*)·β∇E|≤CS log(2+n) β s(1−x)≤CS log(2+n) β I_e,
using sqrt(1−x) sqrt(1−x²)≤sqrt2(1−x). Fermion part≤CS |B_e| by trivial both V bound. B_e=½Tr G^n∂D compact rank endpoint trace, good ≤C by B2 endpoint blocks for actual inverse and Cheb approximation, bad ≤CS rare e^-cβ². Fixed p≥1 ||B_e||_(L^p λ_T)≤C_p. (1),(2):
||R_x^sharp||_(L^p λ_T)≤C_p M S log(2+n), (4)
vs original ||R_x||_(L^p λ_T)≤C_p M S sqrtβ using |∇E|²≤C I_e and improved V. True absolute normalized budgets, not covariance gains. All-field sup both,W polyβ. No independence.

## Real a power for weak-staple sector

Each W summand support s<β^-1, (2) gives probability ≤C e^-3β (β(6−1/β)/2=3β−1/2). E_|signed| |W_x|≤polyβ e^-3β. For dist(x,y)>C'n, Vbar at x differentiating edge disjoint complete remote R_y or R_y^sharp, converse. (3), original covariance algebra, J=1 plus remote polyβ sup:
Cov_original(R_x,R_y)−Cov_original(R_x^sharp,R_y^sharp)
=O(polyβ e^-3β)+O(a^p) every fixed p. (5)

Apply scalar_time_moment.md actual long midpoint reader t>T≫n, incl midpoint, transverse sum ≤N³, fourth-time total ≤CN⁵. Physical a² factor whole error
O(polyβ a^-6 e^-3β)+O(a^p)=O(polyβ a^(12/K−6))+O(a^p). (6)

K=1 gives O(a^6 polylogs), actual weak-staple sector paid at full normalization. K<2 fixed positive power (logs absorb smaller exponent), no K≥2 claim. Fixed cutoff τ=2 yields exponent8/K−6 only K<4/3. Shrinking cutoff preserves (4) because product force bound independent s, derivatives cutoff/exterior don't enter own-link SD. Actual local source improvement/removal one rare contribution, NOT strong-staple covariance. Prior selected mass pays initial window; replacement all admitted m for long. Owner PR268 @1100d8544 rg/RG_ANNEALED_COVARIANT_TRANSVERSE_ENERGY.md and RG_TRANSVERSE_KILLED_WALK_TRANSPORT.md conditional submesoscopic transport not macroscopic integrated force covariance; center symmetry only center-odd not neutral scalar. No Ward tune, diagonal RP or D06 closure.

Evidence strict Lean4.36 five scalar helpers std3, no warnings/sorryAx; Python 16384+4860=21244 exact counted controls. Independent review PASS, not full analytic formalization. No Codex.
