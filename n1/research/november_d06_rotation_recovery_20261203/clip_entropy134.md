# R134 — all-field gap-matched scalar mark and direct constrained entropy at the original microscopic cutoff

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Input `263cdb18d963d7c885aa9789471cc038b4e68388`; frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`, original signed all-AP (native comparison) and strict common inner subpole m∼−1/β, β=4 log N/K. Human Renko6626; native Dot root; separate native Astra source/math review. No Codex, route, G or score change. The new positive representative is the **same original signed physical comparison** at bounded fixed-degree observable level, not a new physical regulator or a globally gapped determinant. This strengthens the direct arbitrary-real-profile entropy bound for the actual gap-matched compressed source of the companion `collective134.md`; no expensive total-variation comparison of extensive exponential observables.

Pinned original source: R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2; R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1 §§1–4, notably (3) and the literal all-field fixed-native-lift complementary-comass cap on every real profile; R129 `root_score129.md` 52d5817e9d57e2a55b3b2a624fe75e8d13f90136 (local spectral density and covariant scalar heat diagonal) and `form_score129.md` 7f630b3ed6b99ca34f00316c66350e5af64b871c (dyadic *operator* form sandwich); `lift_score129.md` ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671 §§1–4 (twice resolvent shift, real MGF and common selected/averaged mass pressure). R133 `observation_hessian133.md` 3d25529a605e121e014d93266f109938d5c48ca5 §1 (actual simultaneous link stencil and Hess estimate). The original common no-mark/positive-lift supplier is PR53 `548321c0d44bf166c895ad11d69bf25978425a54`, `critical_mass_subpole_signed_chessboard.md` f2f17d338387bba7ef075c905fcffe116fae9151 (1)–(5), and the original R87 source perturbed cap. The companion new angularly smoothed gap-matched compression supplies the same true finite read range O(β² logβ). Its actual good-band error, all-field clipping inequality and weighted Fourier tails are essential, not a clipping of a signed probability.

## 1. Uniform all-field bounded rooted scalar mark, even on singular backgrounds

Use H=γ5 D_v=H*, D_v=K+W+M_v, K*=-K, W≥0 and real diagonal M_v≥−c0/β, on every compact field for every real profile ||v||∞≤κ/β. A=W+β^-1 commutes with γ5. A strictly positive, and true covariant heat domination gives ||A^-1/2 E_x||≤C and Tr E_x* A^-2 E_x ≤C(1+logβ) (R129). In the actual H spectral projector P_s=1_[−s,s](H), ||A^1/2 P_s||²≤s+C/β, including any zero singular modes, because Re<D_vψ,ψ>≤s||ψ||² on that range. This is not the false operator order A≤|H|+C/β on arbitrary vectors.

Take u=c*/β with fixed positive c* small enough for both the good gap and the perturbed actual R87 cap. The new smooth even log scalar L(s) has L'(s)/2=f(s)=χ(s)/s, extended by zero near s=0. Here χ is even, is 1 on |s|≥u, zero on |s|≤u/4, 0≤χ≤1, |χ'|≤C/u; all-field L(s)≤log max(s²,u²), exact log s² on the good band. These are the companion angular construction's actual properties; its polynomial approximation L_R (Chebyshev in s/B) has uniform C² error superpoly, including endpoints. The finite-range real log is F_c(v,U)=Tr L_R(H)/4, with identical real Majorana factor as before. Define f_R=L_R'/2.

**The stronger bound uses a genuinely complex shift only in a deterministic finite matrix identity**, not a complex physical source law or a nonnormal spectral theorem. Let B_0=D_v+i u γ5=γ5(H+i u), G_0=B_0^-1=(H+i u)^-1 γ5, ||G_0||≤1/u by Hermiticity of H. Let δ=(c0+1)/β and B_+=B_0+δ I. Its real Hermitian part is ≥A since i u γ5 is skew-adjoint. Consequently ||A^1/2 G_+ A^1/2||≤1 for G_+=B_+^-1: conjugated B_+ has real part ≥I, inverse contraction. Exact twice-iterated identity (same two shifted matrices) is

    G_0 = G_+ + δ G_+² + δ² G_+ G_0 G_+.

A≥β^-1 I, so ||A^1/2 G_+|| and ||G_+ A^1/2||≤√β. Sandwiching the three terms costs 1+δβ+δ²β/u≤C. Because γ5 commutes with A and is a unitary involution,

    ||A^1/2 R A^1/2||≤C,       R=(H+i u)^-1.                (1)

Also its Hermitian part Re R obeys the same bound. No gap of H is assumed and (1) remains valid at zero eigenvalues.

Write f(s)=r(s)+g(s), r(s)=Re(s+i u)^-1=s/(s²+u²). For |s|≥u, g(s)=u²/[s(s²+u²)]. In the transition band and near zero, |f|+|r|≤C/u, |f'|+|r'|≤C/u²; on the high band differentiate the displayed rational formula. Thus for all real s

    |g(s)|≤C z(s),    |g'(s)|≤C u²/(|s|+u)^4,
    z(s)=u²/(|s|+u)^3,    w(s)=1/(|s|+u).                    (2)

Use the low spectral interval |s|≤u and dyadic bands 2^j u≤|s|≤2^(j+1)u up to the fixed norm B. For every such band the operator norm of A^1/2 P A^1/2 is at most C(2^j u+β^-1). For z the nonnegative spectral bound costs C 2^(-2j); summing yields ||A^1/2 |g|(H) A^1/2||≤C and ||A^1/2 z(H) A^1/2||≤C; the signed g itself bounded by spectral positive domination in form. For w the same sum gives ||A^1/2 w(H) A^1/2||≤C(1+logβ). By (1), (2), and the rooted heat bound:

    ||E_x* f(H) E_y||≤C for all x,y.

In particular the **actual finite-range** q_c,x=partial_(v_x)F_c=(1/2)Tr_f E_x* f_R(H) γ5 E_x is real and |q_c,x|≤C on ALL compact fields and real profiles in the admitted cube; polynomial C¹ approximation gives superpoly additional rooted error. For a literal single-link directional derivative J=H', supported on its two endpoint spin-color fibers, |Tr f_R(H) J|≤C||J||, using a fixed number of fiber blocks. This improves the all-field mark of the original Taylor-compressed representative, without claiming a uniform fieldwise inverse or comparing two different mass mixtures. The actual held lift already had O(1) marks but only transferred bounded observables by total variation; this is direct for an everywhere smooth finite-range positive density and all real-profile perturbations.

## 2. Sharper signed full mass/link Hessian using the actual gap-matched cutoff

The exact divided difference of the rational piece is r^[1](s,t)=Re[−(s+i u)^-1(t+i u)^-1] with the continuous diagonal. For the correction (2), for all s,t,

    |g^[1](s,t)|≤C[z(s) w(t)+w(s) z(t)].                       (3)

Proof: let x=|s|+u,y=|t|+u. If y≥2x, |s−t|≥y−x≥y/2; bound |g(s)|+|g(t)|≤C z(s), giving z(s)w(t), and swap for x≥2y. Otherwise x,y are comparable. On a same-sign interval the derivative bound (2) gives C u²/min(x,y)^4, comparable to z(s)w(t). On opposite signs if both magnitudes≤2u use the global derivative C/u²; otherwise |s−t|≥max(|s|,|t|) is comparable to max(x,y), so the numerator bound gives the same C u²/min(x,y)^4. Equal arguments use g'. This estimate is symmetric in the two actual eigenlegs; it does not claim separate positivity of g' or divide by a Pfaffian.

At any real smooth path let J=H' selfadjoint, Q=A^-1/2 J A^-1/2. The polynomial trace identity gives exactly

    F_c''=(1/2)[Σ_ij f_R^[1](λ_i,λ_j)|J_ij|²+Tr f_R(H) H''].

In the uncompressed smooth f this follows by C¹ approximation of f (equivalently C² of L), so repeated eigenvalues and singular H remain allowed. The difference f_R−f has C¹ sup superpoly; its divided difference uniform superpoly by the ordinary scalar mean-value theorem. The rational term is −Re Tr(R J R J), controlled by C||Q||_HS² using (1) twice, cyclicity and |Tr T²|≤||T||_HS². For the g term (3), it is bounded by C[Tr(z(H) J w(H) J)+Tr(w(H) J z(H) J)], both nonnegative. Put Z=A^1/2 z(H) A^1/2, Y=A^1/2 w(H) A^1/2. By finite HS trace duality Tr(Z Q Y Q) ≤||Z||||Y||||Q||_HS² ≤C(1+logβ)||Q||_HS². No absolute-entry Schur assumption on an arbitrary matrix, no eigenvector commutation. Finally in eigenbasis of A,

    ||Q||_HS²≤Tr(A^-2 J²),                                   (4)

by AM–GM on a_i^-1 a_j^-1 and symmetry |J_ij|²=|J_ji|². For mass direction h alone, J=γ5 diag h and H''=0. For simultaneous mass and actual geodesic links exp(t a_e)U_e, literal AP Wilson stencil has J²≤C diag_x[|h_x|²+Σ_e incident x |a_e|²] by fixed row degree and Cauchy; H'' is sum of fixed-rank endpoint-supported link terms of norm C|a_e|². The rooted heat diagonal of A^-2 pays Tr(A^-2 J²)≤C(1+logβ)S with S=Σ|h_x|²+Σ|a_e|². The term Tr f(H)H'' is O(Σ|a_e|²) by section 1. Compression errors are ≤sp ||J||_HS² and sp Σ|a_e|², not a volume amplification, from the spectral DD and the endpoint support respectively. Uniformly at every admitted real profile and field this proves

    |Hess_(mass,links) F_c[(h,a),(h,a)]|≤C(1+logβ)² S.        (5)

Including ordinary Wilson gauge action the pure-link Hess≤Cβ Σ|a_e|², which is consistent with companion terminal observation proof; no assertion of unobserved prior convexity. The logarithmic improvement in the fermion part is distinct from the terminal cap result, and the strong pointwise scalar mark will control the entropy optimizer.

## 3. Direct compressed physical-source MGF for arbitrary real small site profiles

Use the exact source-compatible native lifted weight w_l(v) with tags held fixed during real mass perturbation, not refitted; R87 §4 gives, at all fields and ||v||∞≤κ/β, the complementary-comass bound on the paired clipped singular product with cutoff u=c*/β chosen within its margin. From the literal scalar inequality L(s)≤log max(s²,u²), positive finite-range action F_c(v) obeys exp[-β E+F_c(v)]≤exp(eps) w_l(v,U) uniformly, eps=O(V exp(-cβ logβ))=sp in N. The factor Tr/4 matches one Majorana (each singular value counted twice in paired spectrum). Independently at base v=0, on the actual original no-mark gap event L=log H² and root q_c equals original inverse mark up to sp; off-event the actual clipped absolute integral relative to Z_A is exp(-cβ²), and the new polynomial sup bound is O(1). Thus Z_c(0)/Z_A(m)=1+sp and E_c q_c,x−q_A(m)=sp uniformly, from the same actual R87/R78 normalization and original source denominator; no exponentially big tilt compared via TV. All fixed powers of V=N⁴, a^-1 and β are absorbed on the stipulated calendars.

For every deterministic real h with ||h||∞≤κ/β use the true Taylor formula along v=t h and (5):

    F_c(0)+Σ_x h_x q_c,x(0)≤F_c(h)+C(1+logβ)²||h||₂².

Integrate with the actual positive base μ_c. Use the direct pointwise comass upper and R87 (3)'s genuine double chessboard upper bound for w_l(h) (no inhomogeneous signed denominator). Write A_m for R87 homogeneous-pressure maximal term under the same enlarged strict interval, all centers are per admitted mass. Then

    log E_{c,m} exp(Σ h_x [q_c,x−E_c q_c,x])
      ≤ B0_m||h||₂² + eps_N,
    B0_m=C[1+A_m+(1+logβ)²],   ||h||∞≤κ/β.                  (6)

Actual R129/R96 refined selected mass: A_m=O(β^(1/3)), so B0_m=O(β^(1/3)); the separately averaged B0_m=O(β^(4/3)), not the selected cost. The fixed deterministic profile version averaged over masses before optimizing has the better E log MGF≤C[β^(1/3)+(1+logβ)²]||h||²+eps_N, by the same R129 §4 integral pressure Taylor argument. No mass-dependent profile interchange in that statement.

For any absolutely continuous probability ν against μ_c,m with finite entropy, Δ_x=E_ν q_c,x−E_c q_c,x obeys |Δ_x|≤C. Optimize separately over the admissible real cube in the entropy dual (6). Let h_x=sgn Δ_x min(|Δ_x|/(2 B0_m), κ/β). Then each contribution h_x Δ_x−B0_m h_x² is ≥min(|Δ_x|²/(4 B0_m), κ |Δ_x|/(2β)); for |Δ_x|≤2 B0_m κ/β exact quadratic, else the linear branch. Therefore the **actual constrained dual** is

    Σ_x min(|Δ_x|²/(4 B0_m), κ |Δ_x|/(2β))≤D(ν||μ_c,m)+eps_N. (7)

In particular enlarge B_m=C[β+B0_m] so unconstrained h=Δ/(2B_m) remains admissible by the proven O(1) sup, and obtain Σ|Δ_x|²≤4 B_m(D+eps_N), selected O(β), separately averaged B_m=O(β^(4/3)) (not one common mixed-law moment). For ν=μ_c,m(.|A) at *every* p=μ_c,m(A)>0, multiply by p²: the covariance vector satisfies the same two-branch bound with Δ_x=Cov(q_c,x,1_A)/p, entropy log(1/p). This includes arbitrarily rare actual events and has no total-variation floor. The constrained small-response price is B0_m≪β at selected masses until the cube truncates it; proving that the actual middle response lies in that branch is still a missing estimate. For averaged deterministic h, R129 §4 yields the counterpart for Δ replaced by E_mΔ_m and average entropy, not E_m||Δ_m||².

The companion positive representative agrees with the original compressed physical mark for bounded normalized joint projections up to sp with any common observation experiment (R87). That comparison does not imply (6)–(7) for an arbitrary event in the OLD μ_r at probabilities below the comparison precision; we supply them directly for the genuine new positive finite-range μ_c. No claim of actual H3 physical rotation or lower collective variance from these logarithmic estimates alone; the middle physical covariance and tuned D10 hierarchy remain open.

**Native author replay.** `python -I -B verify_clip_entropy134.py` exit 0: six source pins, six exact genuine directional AP spin-adjoint complex-matrix identities, 474 rational correction bounds, 18,723 divided-difference fixtures, 3,600 constrained entropy optimizer guards. Raw symbolic expression equality initially failed because the separate complex expressions were not in a common normal form; exact Gaussian-rational DomainMatrix arithmetic verified the equality, avoiding an expensive simplification. `lake env lean -t0 -DwarningAsError=true ClipEntropy134.lean` exit 0 with Lean 4.36/mathlib: six finite declarations, standard axioms only, no sorryAx. The unavailable cached Complex/Basic import was replaced by the same algebra over an arbitrary field; no axiom added. Separate analytic and immutable-source review `clipped_review134.md` passed and includes an independent exact checker; its reviewed pre-receipt argument text was unchanged. The actual smooth spectral, entropy/calibrated measure, and continuum estimates are mathematical derivations, not claimed to be fully formalized.

## 4. Consequence for the actual separated-color stationary response — a constant determinant price

This application was noticed by the separate collective-response lane. Use R133 `soft_local_metropolis133.md` blob 3b39bc2036915279c7445c176004fd62b2eca09a and independent `soft_local_metropolis_review133.md` 71f7e59d62115c84a04ce5b96ba039559bab16fc, now for the **new** actual positive finite-range representative μ_c in §1, not by assuming the old μ_r's conditional laws equal. Freeze any exterior of one stored link e. Ordinary Wilson plaquette action restricted to its single fundamental unit quaternion is the same vMF reference ν_e proportional to exp(h_e·U_e) dHaar on S³, |h_e|≤Cβ. The density multiplier is exp(F_c) on that exterior. The rooted polynomial bound in §1 is for each native link derivative **of the entire fermionic trace** (not just a local summand), uniformly in the exterior and unit geodesic velocity. Any two orientations are joined by a shortest S³ geodesic of length ≤π, so osc_e F_c≤Cπ for *every* exterior, including configurations with exactly zero unlifted singulars. Consequently the true max/min determinant multiplier ratio is B_*≤exp(Cπ), independent of β, not the older O(d^4) of the Taylor polynomial rank bound. There is no derivative of a tag or an arbitrary reference comparison density.

R133 proved on that literal sphere reference a dimension-free Poincare inequality and symmetric bump-convolution proposal estimate, then compared the true accepted flux min(ν_e(u),ν_e(u')) times the multiplier using just its single B price; the reference density varies by at most a fixed factor along shifts of radius τ≤c/β. All those geometric/gauge-equivariant frozen complete-face proposals and the laziness/detailed balance construction remain the same, because the new complete read radius r'=O(β² logβ) preserves a separated color of links whose all interaction reads are disjoint. Using B_* instead of O(d^4) in the true conditional variance/energy comparison therefore gives

    gap(MH_e | exterior, μ_c) ≥ c τ² / B_* ≥ c' τ²,
    τ=c''/β: gap ≥ c''' β^-2.                               (8)

This is a genuine new stationary same-law conditional gap improvement (old R133 β^-14 log^-4β), not a global heat-bath gap. For a separated color S with frozen outside O_S including the successor history and frozen genuine B-internal reference leaves, the action factors exactly and the product of lazy reversible single-link kernels has this same gap, independent of |S|. For a real bounded square-integrable f=P_B^{(c)} F of the actual history, g=P_C^{(c)} f, the R133 stationary f-redraw loss lower bound on this same law becomes loss≥c β^-2 E_{μ_c} Var(f|O_S), when C≤O_S and all frozen/reference conditions of R133 hold. Every operator and conditioning in that statement uses μ_c. This improves the quantitative price **if** the actual projected source has controlled collective conditional variance. No proof of such a lower fraction, no old μ_r stationary kernel transfer (bounded fixed-history projection moments alone do not prove this), no uniform global Poincare/mixing or physical low-energy gap. The earlier coherent Fisher upper and direct entropy estimates are compatible, but the original H3 middle response is still unpaid.
