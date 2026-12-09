# R108: stronger weighted moments through a growing number of actual nested gauge kernels

Original Wilson–Majorana, D06 Issue #300 / PR #303, input 65d7f950d406fa2a53513eef37990aeceb5b3932; human operator Renko6626; native Dot root. Independently developed from native R107 reviewer’s R108 dimensional MGF recurrence. No Codex. We use actual normalized auxiliary gauge histories, not a second generated interacting Wilson action, and no assumed physical stiffness trajectory.

## 1. Original measure and exact improvement in one step

Use R107 `lift_mgf_candidate.md` e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4 (1), its separate review 3b8e8b80d4fd76eb71952dfc9c1ab4302b061a0e, original weighted maximal undivided comass measure H_s with true **signed** vacuum denominator and fixed-subpole conditions there; β=4logN/K. For every deterministic fine coefficient vector 0≤u_f≤λ_0=ηβ,

    ∫ exp(Σ_f u_f I_f)dH_s ≤ H_N exp(h_0 Σ_f u_f),
    h_0=(log A_f)/(ηβ), H_N=1+O(exp(−cβ²)).                  (1)

This is the fractional-weight extension by exact level-set decomposition/Hölder on one common positive measure. We retain all positive-input fields, including arbitrary original Pf zeros. At 060bbb817a775fdffec43e2393f6dc53f626bba1, `averaged_compact_block.md` 6344e448e447f0f84770451e227539759b0bad19 §1,(1)–(3),§2,(5), actual consecutive ternary normalized gauge and Majorana kernels, `averaged_compact_coercivity.md` 1beefc7b0e9bdb2de891f5365aa99fa1f3f5839d (8)–(10) finite group words. At each j with actual sides divisible by 3 and nondegenerate retained side≥4, use that exact kernel at prescribed deterministic B_j=4κ_j/g_j²>0. Conditional whole parent gauge U, V_e drawn independently with concentration B_j t_e, t_e=||M_e||≤1 actual average M_e=(1/81)Σ_r P_{e,r}. Set X_e=B_j(t_e−M_e·V_e)≥0; exact Haar rescaling E_K e^{s X_e}≤(1−s)^(-3/2) for 0≤s<1, incl t_e=0. This is reviewed R107, not Gaussian approximation.

**New sharper common-offset comparator.** For a retained plaquette P, use ONE SAME r∈{0,1,2}⁴ around all four edge path words P_{e,r}, with inverse on reversed edge. The endpoint root-to-offset connector and inverse cancel exactly; their ordered product is conjugate to the translated fine 3×3 thin loop H_{P,r} through the common starting offset r. For fixed r the group chord triangle, unit quaternion bi-invariance and five-term Cauchy–Schwarz give

    I(V_P) ≤ 5 I(H_{P,r}) +5 Σ_{e∈∂P} I(V_e,P_{e,r}),
    I(g,h)=||g−h||²/2, I(g)=I(g,1).

This compares four actual noisy links plus one loop without replacing the normalized arithmetic mean by a deterministic product. Average this INEQUALITY over all 81 r (not averaging noncommuting products). Since (1/81)Σ I(V_e,P_{e,r})=1−V_e·M_e = X_e/B_j+1−t_e, and t_e≥T_e·M_e with T_e true thin edge, the actual single-edge row fill length l_r ≤18 implies

    1−t_e ≤1−T_e·M_e=(1/81)Σ_r I(P_{e,r},T_e) ≤ Σ_f b_ef I_f,
    b_ef=(1/81)Σ_r l_r mult_f(e,r).

The multiplicity counts the ORIGINAL noncommuting plaquette filling source, including repeats. The actual 9-face filling of H_{P,r} yields I(H_{P,r})≤9Σ_{f∈square(P,r)}I_f. Hence

    I(V_P) ≤ (5/B_j)Σ_e X_e +Σ_f a_Pf I_f,
    a_Pf=(45/81)Σ_r 1_{f∈square(P,r)} +5Σ_{e∈∂P}b_ef.        (2)

The translated squares are elementary oriented faces, using unoriented I. This new bound does not lose factor 2–4 on each edge mean difference as the prior thin-comparator estimate did.

## 2. Exact row and column counts

For fixed orientation and any fine face f of that orientation, as P runs over coarse plaquettes of that orientation and r runs over all 81 offsets, f belongs to exactly N_appear=9 translated squares. Indeed for each of 3×3 internal tangential offsets in the square, subtract it from the fine anchor; in all four directions uniquely write the resulting periodic coordinate as 3X_i+r_i. The transverse coordinates of the square are fixed by r, and no other orientations contribute. Divisibility and nondegeneracy ensure the squares have nine distinct faces. Thus the column sum of the first part of (2) is 45×9/81=5; its row sum is 45×9=405. R107 source exact b-weighted column is ≤1134/81=14, even after periodic identification counting multiplicity. Each coarse link occurs in at most six elementary coarse faces, so

    Σ_P a_Pf ≤ 5+5·6·14 = 425.                             (3)

R107 actual noncommuting row checker now replayed per each direction separately. The row-length histogram over the 81 offsets for each direction is l=(0,3,6,9,12,15,18), respective counts (3,9,18,21,18,9,3). Therefore Σ_f b_ef = Σ_r l_r²/81=99, since repeated faces retain their multiplicities. Thus

    Σ_f a_Pf ≤405+5·4·99=2385=:R.                           (4)

At periodic boundaries all row words retain the same occurrence counts. The degree-six link incidence and translated square count apply on all stated compatible tori, not at collapsed one-site edges. The attached exact certificate replays all 324 actual noncommuting path rows from pinned word sorter and independently counts the nine translated fills and common-offset cancellation around 81 actual coarse loop words per orientation.

## 3. Exact weighted recurrence with a single original envelope

Let μ_j=H_s(dU)K₁…K_j be positive finite measure on entire gauge histories (marginals as needed), normalized always by same original signed Z_s. For fixed predetermined weights 0≤u_P≤λ_j set u'_f=Σ_P u_P a_Pf, s_e=(5/B_j)Σ_{P∋e}u_P. Equations (3),(4) give 0≤u'_f≤425 max u and Σ u'≤2385 Σu. Set

    λ_j=min(B_j/60, λ_{j−1}/425),
    h_j=2385 h_{j−1}+60/B_j.                              (5)

Then s_e≤1/2 and conditional independent Haar moments cost log≤−(3/2)Σ log(1−s_e)≤3 Σs_e=60Σu/B_j, since −log(1−s)≤2s on [0,1/2]. After conditional integration all incoming weights satisfy previous stage λ_{j−1}; thus by induction

    ∫ exp(Σ_P u_P I(V_j,P)) dμ_j ≤ H_N exp(h_j Σ_P u_P)     (6)

for every deterministic such vector and every actual allowed stage. H_N never multiplies, because the conditional bound for K_j has no prefactor and there is only a single original H_s. No exponential-in-volume loss. This argument also improves the previous separate first-step R107 constants; retains all fields and actual repeated kernels. The law μ_j is *not* claimed reflection positive or Gibbs with the original Wilson action.

## 4. Actual range and all-auxiliary source prices

If the stipulated deterministic kernel stiffnesses on an initial segment obey B_i≥c_B β (conditional unless independently proved for the particular kernel schedule, e.g. a repeated auxiliary choice B_i=β is an explicitly allowed mathematical construction), from (5)

    λ_j≥min(η,c_B/60) β/425^j,
    h_j≤C(2385)^j/β.                                      (7)

For every fixed ε∈(0,1), j≤(1−ε)logβ/log2385, the right side h_j=O(β^−ε), while λ_j≥c β^{1−(1−ε)log425/log2385}→∞. If a fixed δ>0 or a moving δ_j satisfies δ_j²/2>h_j and λ_j(δ_j²/2−h_j)→∞, the mass of simultaneous prescribed coarse bad faces S at stage j is at most

    H_N exp[−λ_j(δ_j²/2−h_j)|S|].                            (8)

One can use unequal thresholds, all-set occupancy and fixed-degree graph animal counts directly. These formulas concern the actual j-th raw normalized history; not merely iteration of a formal Gaussian limit. Number of allowed initial j must also respect actual ternary divisor and retained side, v₃(N)≥j. N=36·3^{2n} supports this slowly diverging number; N=3·2^k supports only one step. The guaranteed depth O(logβ) is nowhere near O(logN) physical mesoscopic scale, and no self-consistent interacting running coupling is shown.

**Joint multi-tier moment (independent reviewer observation).** Fix any depth d among the allowed ones and deterministic nonnegative face weights u_{i,P} for each i=0,...,d, with Σ_i max_P(u_{i,P})/λ_i≤1. For each nonzero tier take t_i=max_P u_{i,P}/λ_i; fill the remaining Hölder weight with the constant 1. Apply generalized Hölder on the ONE common μ_d (not treating its different marginals as independent). The marginal of μ_d at each i is exactly μ_i since later kernels are normalized. Each rescaled tier u_i/t_i satisfies (6). Thus

    ∫ exp(Σ_{i=0}^d Σ_P u_{i,P} I(V_i,P)) dμ_d
         ≤ H_N exp(Σ_i h_i Σ_P u_{i,P}).                      (9)

For instance u_{i,P}=λ_i/(d+1) on each prescribed set S_i gives joint upper bound for ALL their bad thresholds δ_i: H_N exp(−Σ_i [λ_i/(d+1)](δ_i²/2−h_i)|S_i|), assuming positive gaps. Under the slowly diverging depth bound above and fixed δ, these coefficients still diverge uniformly across i because λ_d grows as a positive power of β, whereas d=O(logβ) and max h_i=O(β^-ε). This is an all-cardinality simultaneous scale event estimate with ONE original normalization prefactor, not a scale-by-scale independence argument. No full physical-depth or generated-action claim.

At fixed entire gauge history, all original and any of the retained auxiliary Majorana sources integrate exactly according to R107 `coarse_polymer_sources_candidate.md` 9ca45876b5a601f11f6b171fece474258b48f2c4 §3, separate review ca4ab13a6ada5c669a9a1e099098df4b4b131a4d. Its triangular all-depth Gaussian source-comass envelope is uniform in number of retained levels (row stack norms and complete contact covariance). Therefore (6),(8) also pay arbitrary ordered mixed source numerators at any subset of this entire history stack, with the exact degree weight A_β^{2k} B_src, A_β=√(3β/(2c₀))+√C_g, as defined there. Later gauge kernels integrate one if their fields are absent from the event. No source polynomial is truncated, no Pf division or change of original signed denominator. Fixed physical polynomial rescalings enter B_src; no universal renormalized physical scaling proven. This is an annealed multi-step rare-event supplier for the local mixed GOOD/rough step, not its fixed-exterior normalized log or actual H3 physical angular covariance. No score, G or D06 closure.
