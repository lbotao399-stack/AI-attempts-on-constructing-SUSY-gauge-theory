# Native tilted positive lift and actual all-set first-block curvature moments

Issue #300, PR #303, Wilson–Majorana D06, input daef547e5591e1b795211e3bbd606057b7e64dbc. Human operator Renko6626; new argument by native OpenAI GPT-6.2 Astra review lane, distinct review required for this addendum. This proof does not use the microscopic chessboard or positivity of the unlifted signed density. All costs below are multiplicative. No cutoff-period-independent critical-mass or all-depth assertion.

**Setup.** On the strict strip −b/β≤m≤0, b strictly below the PR #53 pole coefficient, β=4 log N/K with fixed K>0, require a native spectral partition with integer √β≤L≤2√β and N/L even. For first-ternary-block statements require 3 dividing N. Distinct faces are unoriented elementary squares. Write V₀=N⁴, I_p=1−Re_q U_p=chord²/2 and E=Σ I_p. For each real seam σ let
```
dHσ(U) = e^(−βE) max_j (c₀/β)^j F_j(m,σ;U) dU / Z_{m,σ},
                  0≤j≤6V₀.
```
This positive finite measure uses the **original signed vacuum denominator**, not any marked partition. Here c₀ and F_j are the native PR #53 undivided comass constants including at Pf zeros; Hσ(1) is between 1 and 1+sp. There are cutoff-independent constants η>0, A_f≥1 and H_N≤1+C exp(−cβ²), uniform also in the sixteen real seams and m on the fixed strict strip, such that EVERY predetermined set F of fine faces satisfies
```
∫ exp(ηβ Σ_{p∈F} I_p) dHσ ≤ H_N A_f^{|F|}.                        (1)
```
Moreover for the actual first normalized averaged 81-path kernel K, every predetermined set S of retained faces satisfies, with θ>0, A_c≥1 likewise independent of S,N,
```
∫ dHσ(U) K(dV|U) exp(θβ Σ_{P∈S} I(V_P)) ≤ H_N A_c^{|S|}.          (2)
```
In particular (2) is a threshold-free estimate on potentially *positive-density* sets of faces. It contains no additive exceptional floor. For original degree-2j fine marks multiply by B(β/c₀)^j for coefficient absolute sum B in unit decomposable monomials. The normalized retained Majorana auxiliary integrates to one for fine-only marks prior to fine integration. No arbitrary retained Grassmann source is claimed.

## 1. Tilt on one axis and one translated native partition

At PR #53 548321c0d44bf166c895ad11d69bf25978425a54, prefix n1/research/october_ym_majorana_20261124/wilson/signed_window/, use:
- critical_mass_subpole_signed_chessboard.md f2f17d338387bba7ef075c905fcffe116fae9151 (3)–(5): Hσ pointwise dominated by the positive normalized lifted density of any fixed translated compatible native partition; expansion before Berezin is ∏(1+Y₁−Y₀).
- critical_mass_gapped_comparison_seams.md 0e4291f605427ebf8463d55a015dedfb9f44ed93 (1): same lift positive at all seams, fieldwise multiplicative cost exp(O(N³β exp(−cN/β))); original signed Z_A/Z_σ=1+O(exp(−cβ²)) by the first source. This applies to **nonnegative integrands even if their supremum grows**.
- critical_mass_all_ap_reflection.md be98d82487246de323997d672db2f502a037ea08, last section: mixed native L-cell chessboard on original signed all-AP before integrating Grassmann; each root is its own fully reflected type. All axes give positive transfer with transverse real AP signs in the spatial hops, not a Fock parity supertrace.
- temporal_plaquette_transfer.md 546c14a22e50a603767f9c394d32606853f2811e (3),(4): true electric transfer bound for arbitrary prescribed temporal plaquettes. With coupling decreased by fraction λ, the positive Fourier multiplier relative to the native K has operator norm ≤(1−λ)^(-3/2) per selected face. This extends to all-AP with any axis as time by exactly the preceding transfer: transverse spin signs change the common positive Fock multiplier but not electric convolution or the Schatten bound. Its stated mass hypothesis |m|≤1/2592 holds eventually on the strict strip. Thus the **absolute value of the signed** moment of exp(λβΣI_p) over k common-axis faces is ≤(1−λ)^(-3k/2), independently of positions. This is not a pointwise estimate on signed indicators.
- critical_mass_disseminated_lift_cost.md ffb2a3058fedb6f32a9c6a7df92ea0aa52f112bb, (1)–(3) and last paragraph, with critical_mass_quenched_chessboard_review.md a824bb5ad94619f50418782dd6e342c179506a74: all native boxes spectrally marked costs exp(−c₁V₀) even in the *absolute expanded* mass numerator, including scalar determinant prefactors. pure_su2_pressure_ratio.md 322314c45a169ae2df0b9dc7c80bd7716947bbef (1) at 1/2 and the same signed all-AP lower pressure imply Z_g(β/2)/Z_A≤exp(CV₀).

First let F be a set of such common-axis faces, each wholly in a cell of one fixed translated L-grid. Let M=V₀/L⁴. In each cell B, put T_B=exp(λβΣ_{p∈F∩B} I_p), with d such distinct internal faces. Under the original all-AP signed functional the product of T_B(1+Y₁−Y₀) is exactly the normalized positive lifted integral we need. Apply the many-type chessboard to each term after expanding.

For the unmarked type T_B, full dissemination copies all d faces per cell keeping the same original mass, no eigenmarks or shifts. Coordinate reflections preserve the original face planes and traces. All dM faces are distinct and contain the chosen axis, so the electric inequality gives an Mth root ≤A^d where A=(1−λ)^(-3/2). No cell comparison or factorization of a signed indicative event was used.

For each T_B Y_i type, fully disseminated gauge integral has every native box spectrally marked and homogeneous mass m or m+h, with deterministic scalar cost ≤exp(CV₀/β). Let dν_i be its **absolute**, normalized-by-Z_A gauge integrand restricted to all marks, before the T insertions. Thus ∫dν_i≤exp(−c₁V₀). If E_D is the sum of the dM distinct copied fine defects, then 0≤E_D≤E. Since all one-body norms at the two homogeneous masses are bounded, dropping the mark event and using half stiffness gives ∫exp(β E_D/2)dν_i≤exp(C₁ V₀); take C₁≥0 common. Put t=c₁/[2(C₁+c₁)], choose λ=t/2. Hölder on this positive finite measure gives
```
∫ exp(λβ E_D) dν_i ≤ (∫dν_i)^(1−t) (∫exp(β E_D/2)dν_i)^t
                     ≤ exp(−c₁ V₀/2).
```
Hence the wanted Mth root of its signed type norm is ≤q=exp(−c₁ L⁴/2). This step is why a positive fixed tilt λ survives arbitrary cardinality; blindly multiplying by exp(2λβ dM) would not work. Summing expanded norms gives ∏_B(A^d+2q)≤A^{|F|}(1+2q)^M. As M≤exp(Kβ), L⁴≥β², the second factor and the seam/denominator factors together cost H_N≤1+C exp(−cβ²). The argument took neither the absolute value of a local conditional ratio nor a purported chessboard of the positive lift itself.

## 2. All fine face sets without a common axis or grid

For L≥3 use the three translates of the native grid by (r,r,r,r), r=0,1,2 in fine sites. A face at x can straddle a cell boundary only in its two spanning coordinates, excluding at most two r values modulo L. Assign each face to a grid in which it is wholly internal and to one of its two axes. This is a partition F=⊔F_i in at most 12 classes; include empty classes to use exactly 12. In each class the preceding calculation (with its own bounding lift) holds for the **same original positive** Hσ. Generalized Hölder on Hσ yields
```
∫ exp((λ/12)βΣ_F I_p) dHσ ≤ ∏_{i=1}^{12} (H_N A^{|F_i|})^{1/12}
                            = H_N A^{|F|/12}.
```
Thus η=λ/12, A_f=A^(1/12) in (1). The twelve signed functionals from the proof are not being multiplied as if positive; it is Hσ that is common. The conclusion also holds with fractional weights 0≤a_p≤1, replacing |F| by Σa_p: decompose the coefficient vector by the nested sets {a_p≥u}, giving a finite sum with convex weights adding to 1 (include the empty set), then use the same positive Hölder inequality.

## 3. Transfer to the actual first retained curvature including complete noise

At 060bbb817a775fdffec43e2393f6dc53f626bba1 use stage35_followup_20261124/gauge/averaged_compact_block.md 6344e448e447f0f84770451e227539759b0bad19 (1)–(3) and stage40_20261124/compact/averaged_compact_coercivity.md 1beefc7b0e9bdb2de891f5365aa99fa1f3f5839d (1)–(3),(6),(9). For edge e, T=P₀ is its true thin 3-link transport used only as a comparator, M=(ΣP_r)/81 is its full quaternion arithmetic average, t=|M|≤1 and q=V·M. Put X_e=β(t−q)≥0. Given the complete U the X_e are independent (not independent unconditionally). If t>0, X_e=h(1−m·V), h=βt, m=M/t, and the exact local S³ probability is exp(h m·V)/Z(h). Thus E_K exp(u X_e)=exp(uh)Z((1−u)h)/Z(h)≤(1−u)^(-3/2) for 0≤u<1 by the scalar Haar rescaling (4) of the electric source, here with h in place of β. At t=0, X_e=0 exactly, so no mode division required. This uses the actual normalization and cannot be inferred from a Gaussian limit.

Write I(v,w)=||v−w||²/2. Averaging the squared triangle inequality through each P_r, and using t≥T·M, gives for every U,V
```
I(V,T) ≤ 2(1−V·M)+2(1−T·M) ≤ 2 X_e/β+4(1−T·M).
```
Each noncommuting row P_r T⁻¹ has a translated conjugated fine-plaquette filling of length l_r≤18. Triangle and Cauchy–Schwarz yield I(P_r,T)≤ l_r Σ_{f∈row r} I_f, including multiplicities. Consequently 1−T·M=Σ_r I(P_r,T)/81 ≤Σ_f b_ef I_f with b_ef=Σ_r l_r mult_f(r)/81. Source (9) checks the column sum Σ_e b_ef≤1134/81=14 on any compatible torus, keeping repeated positions. Each thin 3×3 square gives I(T_P)≤9Σ_{nine faces f} I_f, by the exact conjugated filling. For a fixed orientation these nine-face sets are disjoint across coarse P's (the transverse fine coordinates are fixed multiples of three and the tangential 3×3 interiors tile the plane), and different orientations use different fine squares. Cauchy–Schwarz applied to the five chord errors of one coarse loop gives
```
β I(V_P) ≤ 10 Σ_{e∈P} X_e
           + β [45 Σ_{f∈nine(P)} I_f +20 Σ_{e∈P,f} b_ef I_f].
```
Inverted edge occurrences preserve chord. For a set S of coarse faces, every edge has at most 6 occurrences among them, hence the bound summed over S is ≤60Σ_{e∈edges(S)}X_e+βΣ_{f∈G_S} w_f I_f, with 0≤w_f≤45+120·14=1725 and |G_S|≤(9+4·81·18)|S|=5841|S|, |edges(S)|≤4|S|. The column count rather than mere volume averaging is used. Take θ=min{1/120,η/1725}>0; after positive conditional integration (1) pays the fine term. One valid explicit constant is A_c=(1−60θ)^(-6) A_f^5841. This proves (2) for all S simultaneously as a family of estimates, not an independence assertion.

**Implication and limits.** For prescribed heterogeneous chord thresholds δ_P, the absolute normalized source-envelope mass of their common exceedance is at most H_N A_c^{|S|} exp[−(θβ/2)Σ_{P∈S}δ_P²]. At a fixed sufficiently large multiple D/√β this is a small base to the power |S| even though the unavoidable conditional noise yields a *positive* density of such exceedances asymptotically for each fixed D. For a bounded-degree face graph with maximal degree Δ≥2 and D so large that Δ² A_c exp(−θD²/2)<1, the rooted probability weight of a connected all-rough witness of size j is at most H_N [Δ² A_c exp(−θD²/2)]^j using depth-first shape counting. A component ≥j contains such a witness. Paying O(N⁴) roots on the logarithmic calendar yields an O(log N) size cap with polynomial reliability; fixed D does not imply constant maximal size or vanishing density. The constants supplied here are intentionally nonoptimized and may be enormous. This controls actual annealed occupancy and unnormalized fixed-degree insertions, not the connected logarithm at fixed outer histories, source covariance on disjoint bad clusters, a generated RG polymer activity, or D06/D10.
