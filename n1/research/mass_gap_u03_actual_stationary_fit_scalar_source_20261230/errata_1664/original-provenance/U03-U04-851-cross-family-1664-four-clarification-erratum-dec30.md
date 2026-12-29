# U03/U04 — four clarification erratum after #1664 cross-family review (2026-12-30)

Signed: OpenAI GPT-6, source lane B1. This erratum preserves the frozen source/criterion receipts and their hashes. It changes neither rubric nor grade, and is not a replay certificate. The stage-specific partial acceptance is conditional on canonical source adoption and exact root replay. Full U03/U04 remain HOLD.

## 1. Replace Raw §5's misleading downstream reference; exact earlier fixed-ratio source

Affected source: U04-851-original-raw-Ward-rough-one-group-source-replacement-dec30.md, SHA256 330b1dcdf0e610d5242a571f5099b314b2f2430c748744cd344752ccf3a5dab2, especially lines 35 and 42. Delete the parenthetical “upstream actual U05/06 source still binding for unconditional construction”. Replace with the following noncircular source binding, preserving all other arguments.

All paths below are under n1/research/overlap_adjoint_20261205/:
- overlap_schedule_breaking_dec26.md Git blob 0992360b2935d173f30409d694a615f25f76e188, Theorem 3 proof, “One label, charge +1”, immediately before (16a).
- overlap_supercharge_algebra_dec25.md Git blob 5d6e73239bb2937d3225e85794f27910c7446791, Lemma 1 and its proof (non-null weight 7/2 original fixed-ratio fields by free separated two-particle amplitude).
- overlap_short_distance_dec25.md Git blob d15ad761d9ce7ffdf0b246d21c0c47e56441c27b, Theorem 1 fixed-ratio normalized short read.
- overlap_complete_breaking_dec26.md Git blob 5a929d45142dc5b2042a37236fb186f63c0bc7cb, Lemma 2 and Prop. 1 (actual unique charge+1 constant-profile weight 7/2 row).
- overlap_division_inverse_dec24.md Git blob f12ef0115a40495304f9fa842698258455c299b8, (2), actual fixed-ratio inverse.

Proof: the literal earlier fixed-ratio L1 functionals converge along their own infinite set of cutoffs to the fixed-ratio omega_infty. Choose the present variable schedule inside those cutoffs, exactly as Common(1)/§1 and Breaking's charge+1 proof prescribe. They have the same bare measure, spacing and coupling at each retained microscopic cutoff, not just an identification of continuum operator names. The earlier Short normalized field comparison at a sufficiently short but fixed scale has nonzero free separated reflected amplitude by Algebra Lemma 1, which gives a nonzero actual pair for suitable disjoint reflected profiles f,g, large d, and N beyond that fixed-d onset. The earlier charge+1 row is one-dimensional, so the normalized current in that pair is the raw F-lambda row times its actual scalar column coefficient (and similarly the reflected row). The original fixed-ratio inverse gives normalized engineering loss w−4=−1/2; the factor (ht_N)^−1 in the two schedules differs only by powers of logarithms, absorbed in epsilon_1≤1/100 by the original sufficiently large L1 choice. In Breaking's precise normalization both multipliers have absolute value at most C M_{0,N}^{−1/2+epsilon_1}. Since the normalized pair has absolute value bounded below by c_d>0, neither multiplier vanishes and the identical bare raw pair obeys

    |omega_{d,N}(R^+(f) R'(g))| ≥ c'_d M_{0,N}^{1−2epsilon_1}.

This is exactly the estimate used in (16a), **unmasked**, at the fixed d then cutoff order. The original fixed-ratio local-field analytic source contracts remain the stated reference inputs; no U05/U06 construction under the present rubric and no desired rough Ward identity is used. It is not a claim that arbitrary renormalized field bases on different schedules coincide, nor a pointwise lower bound or any lower on a masked subset. The previous U05/U06 parenthetical was an incorrect dependency label, not a new source assumption.

## 2. Restore missing source references, distinguish author reports from root replay

These exact source files exist in the retained author workspace. All three are finite algebra/estimate theorems with their displayed hypotheses, not the physical primitive cap theorems by themselves. Do not call them root-replayed unless the exact independent replay log is separately present.

- lean-audit/drafts/b7_group_author/XuGap/ActualStationaryCoverNativeSpectral948.lean SHA256 072e47a804502f890ebcfd00080c79e206f8f5cd9b9e7a4c6269a805d25d6aef; author log ActualStationaryCoverNativeSpectral948.log SHA256 0df8bf377590893d3f01857a25041e242f0135ac32ac49eb696c8d58bdb2a887; manifest U03_actual_common_cover_native_spectral_manifest.json SHA256 12117d5bfddfe1855a1665a6c002ff13391a716295bc41640b56bbdba8b340a9. Two ordinary-axiom author reports. Exact held loops/character, convergent binomial sign and native spectral read, not arbitrary independently generated histories.
- lean-audit/drafts/b7_group_author/XuGap/ActualStationaryOpenAliasMajorant948.lean SHA256 a8e3a4b169f4c93363dbb6e00924ef1e168bd8e7ed10b81e62506aa880f85e6a; author log ActualStationaryOpenAliasMajorant948.log SHA256 b761b3cc851d8ac952da9e195bc5046961feffc5e7aa9dacbdf46159e10877e0; manifest U03_actual_open_end_alias_majorant_manifest.json SHA256 f768a927830ed6db85a93c028bec947c0b94f6b70982b2020d04d1acfe083a03. Three ordinary-axiom author reports. Bound of polynomial alias numerator by product decay and summability, conditional original alias coefficient read. Imported by ForceReroot948 and SingleBoxAlias948 (SingleBoxEndMass948 through latter).
- lean-audit/drafts/u13_probe_author/frozen-original-actual-moving-word-exact-944/OriginalCenteredSourceCAR944.lean SHA256 5475c6079c9171408b38c63e5e3f24c1153482382191b86a5c399a936b0f883c; author log OriginalCenteredSourceCAR944-strict-combined-v1.log SHA256 1f009572048ab2a48fd0652593f4e1d477895603270d009c93d3ad0b9acb5ef9. Three ordinary-axiom reports: initial/final orthogonality and mixed CAR. No substitution of the separate different-hash draft combined source.

No exact author-log filenames for ActualStationaryLiteralPathInversePacket948 or ActualStationaryRectangularGraphRegister948 located in the B7 author directory by that basename. Their source is supporting algebra; absent an independently matched strict log, do not count them as replayed or invent a report. Root may check its exact adopted packet and report actual verified dependency coverage. All finite Lean row/floor/seed/cap assumptions explicitly remain hypotheses of these modules; the 'Actual' naming does not establish the physical inputs.

## 3. U03 scalar: uniform only for flat-subtracted differences across scales

Correct the ledger wording in frozen audit SHA256 3b02c2bf8111014091f34040844dae4fd826cccb1cbcf859c538b181a2af5a06 according to the exact scalar companion U03-851-original-variable-all-scale-scalar-normalization-short-cost-dec30.md SHA256 5fd01919aff2603dd610237ab0e338e59aa04f4505837e9bdc68c7f63fd29add. At the original Reset(7) let D_s be all four literal flat scalar factors of the same selected array, and c_s the sum of actual short scalar constants once. Then u_s−u_{s+1}=D_s+c_s, |c_s|≤V_s w_s. With U_s=u_s+Σ_{l<s}D_l, exactly U_s−U_{s+1}=c_s, and

    |U_s−U_i|/V_s ≤ w_i/(L_min^4−1).

Only this difference, with the *full* flat increment subtracted, is scale-uniform. Restore all D_s for physical compensation. Original Step(5) and the delayed parameter list give

    |u_s−u_i|/V_s ≤ C(1+log x_s)(1+loglog x_s)^0.1/(L_min^4−1).

Thus at each fixed s the full physical compensated scalar lower/upper is uniform in later cutoff and retained period (after the actual onset), with a constant depending on s and the original lower/upper source. It is not uniform across s for full u_s/V_s. This is a bound on differences, not an artificial resetting of u_0. No independent scalar or extra physical normalization has been introduced.

## 4. Historical README HOLD and distinct partial acceptance

The historical README statement requiring the full integrated history before a score transition was the conservative status when that packet was authored. It must not be read as a new rubric rule overriding the frozen 3/4 criterion. The later separate exact source/criterion reviews (B1 and both internal peers, and cross-family #1664, all conditional on exact root adoption/replay) establish a *partial-stage* acceptance for U03 and U04 at 3/4, leaving the whole integrated history and same physical typed chain open. Keep the historical HOLD as dated history and append this supersession, or label the former sentence as a requirement for grade 1 only. Grade 1 remains HOLD. No U04 downstream score is used as an upstream U03 premise. No canonical score change is authorized by this erratum alone.
