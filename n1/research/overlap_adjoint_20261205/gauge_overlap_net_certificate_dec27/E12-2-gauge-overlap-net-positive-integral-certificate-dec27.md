# Rigorous sign of ordinary net spin1 gauge overlap, Dec27
Signed /root/np_coefficient_rg. Companion E12-2-native-gauge-overlap-joined-smooth-forest-dec27.md, independent scoped ACCEPT by 945 and 947local (relative actual net theorem under original common model, not independent b_N/c_N, not full E12). This note provides ordinary exact interval sign, request independent numerical/algebra audit.

Notation and source scope: D=A_K−E_K exact normalized #1060 gauge spin1 arm minus literal centered SD comparator, same frozen q_N. R chosen Tr X_- X_dot+, output R_{+dot+}; field-order positive Berezin exponent; canonical ordinary Feynman gauge, adjoint SU2. Independent root leg p derivative coefficient a (certified #1060), barred leg q derivative J_q, two-source joined hard 1PI coefficient I_DR. Exact free U read +1 both, centered E read0 on p, −2/3 on q; overlapping E deletion also −2/3 R (explicit Wick sign in companion). Thus aggregate d_loc=I_DR+J_q−a. This is the net local gauge response after explicit tree comparator subtraction; nonzero O(1) comparator contact not included. Physical relation under original accepted source matching is d_phys = (d_loc/v_can) v, v_can=1/(8π²), with old exact R factors canceled, selected same cutoff-volume sequence. No full fermionic/BKR coefficient, arbitrary source scheme, or flat NP claim.

## Exact scalar reductions
a: original immutable certificate #1060 f6cc104fb5a9217616afe5b74576a6f2aaaf8a9f, strict independent revision 2245279cc4d9c52b696676a44f98f7d157bf3419; a in [.00045784786193102384,.0008042012064790571]. Its angular residual a−S exact, S=−5E₂/(9A³), ∫S=−5 Z0/36−5/(144π²), Z0=∫1/A in [.1549329853774398,.15493438149590594].

I_DR: first explicit 36×36 mixed Wick cycles from two graphs D0,R,V1² and D1,R,V1, second independent compact internal-propagator source master S→S R_B S, six distinct split gauge-label assignments. Agree finite N2/4/6/8 <1e−17. Exact scalar Laurent reduction from latter, Gaussian-rational arithmetic and sign-flip/permutation average: 8253 live DAG nodes, 16327 final Laurent terms, 2629 cosine terms, 344 elementary terms, 40 numerator over T² B³ A (B=W−1+A/2). q: independent analytic q dual jet of original seven assignment #1060 master, 12576 live DAG nodes, 60946 Laurent terms, 9680 cosine, 1085 elementary, 72 numerator over W T³ B³ A. Exact table scripts verify all expected angular rational coefficients. Three generic/soft orbit numerical cross-checks each, max error 1.2e−12. No fitting of angular table from samples.

A=Σ a_i, a_i=4 sin²(k_i/2), b=E₂/A²,c=E₃/A³,d=E₄/A⁴, W=√(1+A²b/2), T=W+1, Q=1/2+Ab/(2T)=B/A. Domain A∈[0,16], b∈[0,3/8], c∈[0,1/16], d∈[0,1/256]. Raw DR sole negative A exponent −5b/(9 A T³Q³). Raw q sole two negative exponents 2/(3 A W T³Q³)+8b/(9 A W T⁴Q³), both positive. All remaining exponents A nonnegative. This proves IR integrability without a continuum limit extrapolation.

## First coarse sign certificate (already enough)
DR subtract S exactly: with X=TQ−1=Ab/2+A² b/(4T), negative term minus S equals +5 b²/18 Σ_{j=1}³(TQ)^−j +5 A b²/36 Σ_{j=1}³ T^(−j−1) Q^−j. All bounded terms, direct outward 32 symmetric grid box intervals (signed cosine symmetry exact, integer orbit multiplicities; use same independent #1060 trig Taylor and directed arithmetic), add ∫S. I_DR in [−.03955994867753434,.044228229650868374]. q bounded 65 terms same directed 32-grid Horner interval [.08421226353614851,1.173243034436219], no singular origin issue because singular terms omitted. Two positive singular terms together ≤(5/6)/A using W≥1,T≥2,Q≥1/2,b≤3/8; add [0,5Z0/6]. Consequently J_q in [.0842122635361485,1.3023550190161408], combine directed with DR, a gives d_loc∈[.043848113652135076,1.3461254008050787]. Strict nonzero regardless midpoint values.

## Tighter aggregate subtraction
Common S of DR and a cancels EXACTLY in d. q singular leading S_q=2/(3A)+4b/(9A), ∫ S_q=7 Z0/9+1/(36π²), from earlier exact punctured IBP ∫b/A=Z0/4+1/(16π²). Difference q first singular and 2/(3A):
 −(1/3)A b W^−1 T^−4Q^−3 −(1/3)b Σ_{j≤3}(TQ)^−j −(1/6)Ab Σ_{j≤3}T^(−j−1)Q^−j.
q second singular minus 4b/(9A):
 −(2/9)A b²(W+2)W^−1T^−5Q^−3 −(2/9)b² Σ_{j≤3}(TQ)^−j −(1/9)A b² Σ_{j≤3}T^(−j−1)Q^−j.
These identities use W−1=A²b/(2T), X/A=b/2+Ab/(4T), (1+X)^−3−1=−X Σ_{j≤3}(1+X)^−j, and 2/(WT)−1=−(W−1)(W+2)/(WT). Thus aggregate bounded residual is exact sum of q regular + above q corrections + DR regular and S correction − original a−S rational table. Group common T,b denominators in Horner representation, using A b/T capped by √(.75). Same accepted interval jet arithmetic and two-point Gauss tensor with fourth derivative bound per coordinate away origin, direct interval near origin. At N16:
 residual ∈[.027926087465762955,.5330075530880182], Gauss point (not certificate) .1855120638359288;
 ∫S_q ∈[.12331791039474026,.12331899626465852];
 aggregate d_loc∈[.1512439978605032,.6563265493526768].
This tighter strict positive interval is independent of separate coarse enclosures. Midpoint center suggests d≈.309, not a precise certified value.

## Standalone replay
Paths relative to the saved explanatory note, all .py require NumPy and ordinary SymPy QQ_I (scalar reductions). No private/runtime path dependency.
- check_E12_KR_bare_DR_quadratic_cycle_dec27.py, check_E12_DR_bare_internal_source_master_dec27.py: finite numeric independent cycle controls, optional.
- check_E12_K_to_U_bare_EOM_qleg_analytic_DAG_dec27.py: independent q analytic master finite numeric, optional.
- check_E12_DR_bare_exact_scalar_reduction_dec27.py and check_E12_K_to_U_bare_EOM_qleg_exact_scalar_reduction_dec27.py: exact standalone Gaussian rational scalar generators, print and assert angular tables (longer replay, ~minutes).
- Exact data E12_DR_bare_raw_angular_terms_dec27.txt, E12_K_to_U_bare_qleg_raw_angular_terms_dec27.txt.
- check_E12_DR_bare_interval_dec27.py 32: coarse DR directed enclosure.
- check_E12_K_to_U_qleg_and_net_DR_positive_interval_dec27.py 32: coarse q and net directed certificate.
- check_E12_net_DR_qleg_IR_subtracted_interval_dec27.py 16 (or higher N): tighter aggregate, embeds original a−S rational table from immutable #1060 plus exact q/DR tables and correction terms. All sums sequential outward; accept only certified original Z0 interval. No fitting.
Every exact numeric statement is ordinary regulator fixed-gauge perturbative coefficient. Actual physical net coefficient follows only through independently scoped ACCEPT of complete joined model/forest with original q_N comparator, full Cartesian support, exact E deletion and normalization; not an all-order correction or E12 gate closure.

Final stronger N24 directed aggregate replay, exact 17550 symmetric cells: aggregate bounded residual [0.17821747126907594,0.19292301592805608], Gauss point .1855120646509722, singular integral unchanged. Therefore
  d_loc ∈ [0.30153538166381616,0.31624201219271464].
The outward ratio d_loc/v_can=8π² d_loc∈[23.808279439626855,24.969468442772587]. This is a signed net gauge-arm overlap local coefficient relative to the previously measured singleton anomaly v, not a total overlap anomaly or physical coupling correction. Restore exact O(1) E_K tree deletion separately in unsubtracted convention. 947local independently ACCEPTed coarse strict positivity/orbit arithmetic and full actual joined model under binding assumptions (appended signed audit in companion joined note); 945 independently ACCEPTed full actual joined synthesis with exact q_N, χ/rate and decomposition in separate signed audit. Additional independent exact angular reduction audit pending at time of this note.

Independent 947 interval/orbit arithmetic: verified exact N32 symmetric cell count 52360 and weight counts {1:32,4:992,6:496,12:14880,24:35960}, total weight 32^4, clamp (Ab/T)^2≤.75, bounded angular elementary maxima, origin interval handling, Horner exponent transform, positive q singular lower discard, directed signed weight sums. ACCEPT coarse strict >.04384 with his own deliberately slack arithmetic (no full NumPy rerun). See signed append to joined smooth forest note. The stronger N24 uses same directed Gauss/error as independently accepted #1060 and exact aggregate subtraction documented above; independent replay if needed.
