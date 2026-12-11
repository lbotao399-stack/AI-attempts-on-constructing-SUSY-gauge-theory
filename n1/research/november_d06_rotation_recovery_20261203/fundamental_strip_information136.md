# R136 — fundamental reflected strips improve the native intermediate observation information

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Input `9e9a68c09017466df830cd429c9c6beaa46c35ad`, frozen catalog `496b64b7c802cf87e13431a8b22630ea45a352a2`. Human Renko6626, native Dot root; separate native AI source/math review requested. Strict inner-subpole, equally even all-AP original torus, negative mass in the same admitted strip, β=4 log N/K, V=N⁴. This is a sharpened **actual** intermediate auxiliary observation estimate, not physical anisotropic mixing, D06 completion, or score/G change. No Codex.

## 1. Source pins and new fundamental rather than adjoint strip bound

Read R94 `actual_reflected_strip_moments.md` blob cf11ba11c3c2b4897555913fa5e36de0b4096aee §§1–2 (central-site shared-link reflection, previously stated for adjoint matrices only), original `source_transfer_theorem.md` 75324f1cb1179284b54652d2eb2dc8f16e2087a5 (19)–(23), original four-axis `critical_mass_all_ap_reflection.md` be98d82487246de323997d672db2f502a037ea08 at 548321c0d44bf166c895ad11d69bf25978425a54, “The cut”, R84 `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1, R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 (bounded signed comparison), R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 (same actual bounded invariant comparison for μ_c) and `observation134.md` 85075931978ed840c8ded1a6905d6971b9dc17e0 (literal quaternion Gaussian channel), R135 `orbit_middle135.md` b2e3a222845b2395fc0fb33ac53245cdecd5db94 (earlier fixed-small-time estimate), `capped_source_trace135.md` 754a39db6bee776b6476764634c341c3329efa33 (selected and separately averaged/capped trace). The geometric box and conditional cut-entropy argument of the independent R136 sparse lane is reproduced below in its sharper reflected form.

Let Ω be the literal signed original scalar unmarked all-AP normalized functional, μ a genuine positive representative μ_r or μ_c at the same mass. Write sp for its actual uniform bounded invariant fixed-mark comparison error, smaller than each fixed N-power. For a width-one fundamental strip rectangle of length l along any axis, let

    D(l)=E_μ |hol(U_rect(1,l))−1|²

in the unit quaternion Euclidean norm. We prove D(l)≤C l/β+sp uniformly for 1≤l≤N/4. **Using an adjoint chord alone would not suffice** because −1 is invisible in that chord. The original full fundamental gauge variables are present in the physical transfer, so we repeat R94's actual central-site argument for quaternion components rather than infer this from the adjoint bound.

Take N=2n, time along the long axis, two adjacent spatial endpoints, and central short spatial link at time 0. For |j|≤N/4 transport the fundamental short links at ±j along the two straight temporal rails to the central endpoints, and denote the resulting unit quaternions X_±j, with true central X_0. They transform under the original gauge law by *common left and right unit-quaternion multiplications*, real orthogonal O(4) transformations on the embedded components. Thus r_j=<X_j−X_0,X_{−j}−X_0> is a real bounded original gauge-invariant mark. The chord norm |X_j−X_{−j}| equals the actual fundamental rectangle chord length 2j, by norm preservation under rails/inverses; no assumption on center signs. Its half chords have strip length j.

Choose temporal gauge on the open history with sole residual holonomy at the remote cut opposite 0, so all rails in [-j,j] are identity. This is the same Haar change of variables and corresponding adjoint transform of fermions as the actual R94 proof and original coherent transfer. The literal gauge coefficient on the positive half is component a of U_short(j)−U_short(0), real in the fixed quaternion coordinates. It depends on the common central spatial link; it is scalar multiplication commuting with the central split vF, so it is not an unaccounted boundary insertion. Let A_a be the open operator from 0 to n, full T kernel product with this bounded real coefficient on the original two slices. At the fixed finite cutoff T is the actual selfadjoint positive coherent transfer (full compact spatial gauge Hilbert/Fock space, not projected at intermediate times), with continuous bounded kernel there; hence A_a is Hilbert–Schmidt. Reversing the history in time leaves the spatial-link coefficient in the same coordinates and takes the kernel to A_a*, with adjoint preserving its real numerical coefficient. There are no fundamental fermions introduced by this gauge coefficient. Closing the remote ordinary AP Fock trace integrates the residual gauge holonomy to the original orthogonal Gauss projection P; it commutes with T. Both halves have the native split multipliers and unmarked remote cut. Thus the **sum** over four common real components, not individually invariant coefficients, gives

    Ω r_j = Z⁻¹ Σ_{a=0}³ Tr(P A_a A_a*) ≥ 0.                     (1)

The positivity is a full-Hilbert trace of positive squares against P; no insertion of P between the two colored half operators and no pointwise Pfaffian positivity. R94 used the same trace argument for the real entries of an adjoint link. The common orthogonal transformation of the fundamental quaternion entries is exactly what is needed for the original contracted mark and restored gauge invariance. The original four-axis transfer is valid along any chosen rectangle axis because all four fermion periods are AP. This argument does not claim fundamental charge propagation by any separately neutral projected observable or a new reflection assertion for μ.

The bounded r_j comparison gives E_μ r_j≥−sp uniform in j, since |r_j|≤4 irrespective of length. Consequently, by the ordinary real norm polarization on this **positive** μ and translation invariance,

    D(2j) ≤ 2 D(j)+sp,  j≤N/4.                              (2)

For j=1 the original fundamental squared chord is exactly 2(1−Re U_p) =2(1−Tr₂ U_p/2); R84 gives D(1)≤C/β. This is the actual fundamental action, not an adjoint reconstructed expression. Iterating (2) for dyadic l≤N/2 gives D(l)≤C l/β+l sp, still uniform sp after a polynomial factor. For arbitrary 1≤l≤N/4 split into consecutive dyadic lengths l_k, distinct powers of 2; the concatenated strip holonomy is an ordered product of transported component holonomies. Bi-invariant chord distance satisfies |AB−1|≤|A−1|+|B−1| for unit quaternions, and conjugation/inversion preserve it. By positive μ Minkowski and translation invariance,

    √D(l) ≤ Σ_k √D(l_k) ≤ C√(l/β)+sp,

using the geometric sum of √l_k and absorbing polynomial factors. Square to get the claimed **diffusive** fundamental second moment. No reflection across a touched remote cut or periodic winding is used.

## 2. Actual interior-to-flat Gaussian entropy at growing t

Fix arbitrary deterministic stored observed link set S, s=|S|; the hidden U is gauge invariant μ and we observe J_e=t g_x U_e g_y⁻¹+√t G_e with independent uniform site-gauges g and independent standard real 4D Gaussians G. The joint orbit O=[U],J equals the original unaveraged native orbit experiment, not the raw-frame mutual information (R134). Let integer L with 1≤L≤N/8. Divide each periodic coordinate into ceil(N/L) contiguous arcs of length ≤L, using balanced lengths; translate the product partition by a uniform deterministic shift family. Each oriented nearest-neighbor link crosses a cut with probability ceil(N/L)/N≤2/L. Hence there is a deterministic shift (chosen from S only, not U or J) with cut subset S_cut of cardinality ≤2s/L; write S_in=S\S_cut.

Choose a full coordinate-ordered spanning tree rooted at the lower corner of each box, **using all underlying edges in the box even when unobserved**. The tree root path goes monotonically through coordinates 1,2,3,4 (in the unwrapped non-winding box). Gauge-align U by the corresponding deterministic parallel transports so tree links become identities; write V_e for a box interior link in this chart. For its axis k, the difference between the canonical path to its head and canonical path to its tail followed by e is just moving the one new k-step past the later coordinate blocks; each swap of a step past a whole coordinate block forms one width-one rectangle of length ≤L, at a possibly transported base point. Thus the closed chord is an ordered product of at most three conjugated fundamental width-one strips (omit zero-length factors); it is exactly identity on tree edges. This holds without commutation or abelianization. The earlier R136 triangle bound using elementary plaquettes costs L²/β. The new actual (2) and Minkowski over at most three strips improve it to

    E_μ |V_e−1|² ≤ C L/β+sp,      e in S_in.                (3)

All rectangles have deterministic positions given the box, edge and shift; no minimizing paths depending on field. Gauge-transforming by the tree transports does not affect the independent Haar site-gauge law for the channel conditional on U.

Compare the positive output law J_in of each fixed U, after this gauge alignment, to the flat-within-box actual Gaussian channel with all interior V_e=1 and the same iid site Haar g. This is a reference conditional density independent of U, not a new physical prior or an observer releasing hidden gauge coordinates. Enlarge both conditional laws by the very same latent g; their relative entropy is the expectation of Gaussian KL, which with equal covariance t I_4 is (t/2) Σ|g_x(V_e−1)g_y⁻¹|². Forgetting g cannot increase KL. Since average conditional KL to a fixed reference decomposes into mutual information plus nonnegative KL of the output mixture, (3) yields actual

    I(O;J_in) ≤ C t s L/β + sp.                          (4)

No independence of U inside or across boxes. The reference output law may correlate links through shared latent site gauges; it is not product of raw coordinate marginals.

For cut edges, the chain rule and data processing bound

    I(O;J_cut | J_in) ≤ I(U,g;J_cut | J_in) ≤ 2 |S_cut| log(1+t/4).  (5)

Indeed given U,g, cut noises are independent of all interior outputs and have differential entropy 2 log(2π e t) per edge. Conditional on interior outputs, the conditional signal is supported on vectors of length t, so its covariance trace is ≤t². The independent Gaussian noise gives conditional covariance trace ≤4t+t². The maximum entropy inequality for equal trace of a covariance (Gaussian comparison plus AM–GM on 4 eigenvalues) gives at most 2 log(2π e (t+t²/4)) per edge. Subadditivity in cut edges, even though their conditional signal means may be correlated, proves (5). No conditioning on a zero-probability raw direction, no radius approximation, no assumed prior mixing. All output densities smooth positive for t>0 at each finite cutoff. The chain is U→O→J because of full site Haar, and the joint has the same per-mass orbit law as the original observation; conditioning on J_in does not change the conditional noise independence given U,g.

Combining (4),(5), for any admissible L,

    I(O;J_S(t)) ≤ C s [t L/β+ log(1+t)/L]+sp.             (6)

The superpoly is uniform for t≤C_p β. For fixed t0>0 and range t0≤t≤C_p β, choose L=ceil(sqrt(β log(1+t)/t)); it is ≤N/8 cofinally; the expression inside the sqrt is ≥1 for all sufficiently large β, since t≤C_p β and log grows for t comparable to β (more formally t/log(1+t) increasing, max at C_p β). Therefore rounding costs a constant. In this entire intermediate window,

    I(O;J_S(t)) ≤ C s sqrt( t log(1+t) / β ) + sp.        (7)

In particular I/s→0 for fixed t>0, for t≤β^(1−δ) fixed δ>0, and even t≤β/(log β)^(1+δ). This is a nontrivial actual upper bound beyond previous R135 fixed tiny t0; at t~β its √logβ price still improves on the raw single-link O(logβ). For t≤R135 t0 retain min with actual C s t²(β^-2+e^-cN), which is much sharper there, and with R134 very-early t⁴. The source trace consequence must use this min and actual capped pressure, not claim a new physical-a power.

## 3. Actual trace consequences and explicit limitations

Let T_m = Σ_x E|E[q_c,x|J_S]−E q_c,x|² centered **at the same mass**. R135 capped_source_trace135.md gives for i=(I_m+sp)/V, p fixed 2<p<3, θ=(p−2)/(p−1), b_p=2p/5+3/10,

    T_m/V ≤ C_p min(β^-11/10, (β+B0_m)i,
                      B0_m i + (β i)^θ β^(-b_p/(p−1))).

Use i≤C(s/V) sqrt(t log(1+t)/β)+sp, and at selected mass B0_m≤C β^(1/3). This strengthens the upper bound from the raw-channel information C s log(1+t) on the actual sparse intermediate for all t in (7), with no transfer of unbounded moments between representatives. In particular the coarse selected linear price is C s sqrt(β t log(1+t)), instead of C β s log(1+t); this remains far too large after the physical angular price a^-2 P^-4. For separately centered admitted mass average the information estimate is uniform in m and R129 weak tail Pr(A_m>u)≤min(1,C β^(1/3)/u) applies to B0_m=C(1+A_m+log²β), with variance uniform. Direct R135 split with A_m≤β^k gives the same trace formula with first term C_k β^(1/3)logβ · i, the nonlinear term plus C β^(-23/30-k), and independently the coarse average C β^(4/3)i. Take the min of established bounds, not a hypothetical averaged adaptive optimizer. Bounded conditional projection comparison returns the actual original μ_r normalized scalar traces up to sp.

This controls a growing auxiliary observation window and reduces its information price, not the signed far angular response weighted by a^-2. It does not establish spatial decay of conditional means, posterior mixing for t≪Cβ, a lower explained-variance fraction, R127 physical low-energy Gram suppression, tuned critical trajectory, rotation of the full physical hierarchy, D10, or D06 completion. Donor PR268 at 8a00cbf02652b030073c3a0b34b2db3383a21c8b, b085_regular_cayley_soft_subspace_2342.md 51d5ad918f22a6acc92cad7547ec98cdfd966064 treats the independent overlap softly separated cluster and exact Cayley contrast Hessian; no original Wilson transfer from it.

## Native author replay and scope

`FundamentalStrip136.lean` formalizes the finite component polarization, nonnegative projected square, dyadic error recurrence, three-strip squared estimate and rounded balancing inequality. First strict run caught reversed finite-sum rewrite and unused hypothesis; after correcting both, actual command `lake env lean -t0 -DwarningAsError=true ../../r136_research/FundamentalStrip136.lean` from lean-tools/audit with native Lean 4.36 exited zero. All five declarations print only standard propext, Classical.choice, Quot.sound, no sorryAx. `python3 -I -B r136_research/verify_fundamental_strip136.py` exit zero on 9 immutable source pins, 120 real quaternion invariance/center/polarization fixtures, 96 noncommuting full 4D axial paths and 108 literal transported width-one strip group identities, 120 projected-square fixtures, 1440 exact dyadic error controls, 440 rounded optimizer guards. Separate independent AI source/math review by `r136_strip_referee` passes (see `strip_reflection_review136.md`); the independent exact tests additionally use projected open sewings with shared endpoint coefficients. These checks support the finite algebra and geometry, not a claim to have formalized full AP transfer positivity, continuum limits or analytic information inequalities.

## All-clock refinement (independently reviewed)

The uniform bounded-observation comparison error in (3) can be absorbed into C L/β **before** multiplication by arbitrary t, since L≥1 and β grows logarithmically. When there are no nonzero strip factors the chord is exactly zero. The actual prior averaged chord bound is therefore C L/β for all late cutoffs, without additive sp. Put b(t)=log(1+t/4); (6) may be written C s[A L+b/L], A=t/β, with no additive error and **all** t>0. The raw conditional Gaussian comparison (5) used for every link also gives I≤2s b. For x=√(b/A), x≤√β/2 follows from log(1+t/4)≤t/4. If x≥1 choose L=ceil(x)≤2x, cofinally ≤N/8, so A L+b/L≤3√(A b). If x<1 then b<A and b≤√(A b) already. Thus the sharpened true actual result, uniformly all t>0, is

    I(O;J_S(t)) ≤ C s min{ b(t), sqrt(t b(t)/β) }.             (8)

The actual R135 weak-time curvature-squared upper bounds remain separate and stronger there. The conclusion about a growing vanishing-information window is unchanged. Independent reviewer r136_strip_referee explicitly reviewed this all-clock strengthening in the final version of strip_reflection_review136.md. Added finite all-branch guard smallRootBalance to the same strict Lean file; six declarations now, and final replay below.
