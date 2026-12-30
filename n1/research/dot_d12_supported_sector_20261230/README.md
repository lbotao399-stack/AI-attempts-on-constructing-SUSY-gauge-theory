# D12 supported-sector selection in Lean 4.32

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap D12. Human operator Guo Shaoyang (guoshaoyang-pku); OpenAI Dot, proof and remote verification. Input main 8a29402082e1cfb14d17cb725f009726eb8cc08e. No milestone or score change.

Direct natural-language source: [Supported selection of the ordinary vacuum sector, §2](../overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md), blob f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5; [Sectors, Theorem 3 and §4](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md), blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de. The source selects a compact positive-measure subset K1 of the simultaneous good set after Lusin, replaces it by the support of the restricted measure, then minimizes a separating coordinate enumeration successively. This packet formalizes the actual support and selection step, not the analytic upstream construction.

[SupportedCore.lean](SupportedCore.lean) proves the following:
- DotD12.supported_core: in a second-countable Hausdorff space with measurable opens, if K is compact and μ(K)>0, K'=supp(μ|K) is compact, nonempty, contained in K, and μ(K')=μ(K).
- DotD12.core_local_mass: every open neighborhood of any point of K' has positive mass even after restriction to K', as required for the original normalized local central vectors in §3.
- DotD12.simultaneous_witness: a countable family of conull conditions for a probability measure has a simultaneous witness, with no zero-measure vacuity.
- DotD12Selection.lex_unique: successive minima of continuous real coordinates separating points give exactly one point in the nested nonempty compact intersection. The stages are defined by the actual minimizer sets, without assuming a choice of minimizing vector independently at each step.

The actual coordinate cube is compact metrizable and its countable coordinate projections are continuous and separating. Combining the supported core with the lexicographic uniqueness gives the point of the adopted selection for the already supplied compact set K1. If K1 lies inside the simultaneous good image, the selected point still lies inside it. The conull good-set construction, central spectral decomposition, injective Borel coordinate map/inverse, simultaneous Lusin step, common field/charge source laws and physical gauge identification remain upstream hypotheses, not formalized by these four theorems. In particular this does not assert a complete SYM existence proof, condensate, or mass gap.

Actual isolated remote Lean 4.32.0 compiled with the preexisting Mathlib cache, exit 0, generated olean. All four endpoint axiom sets are propext, Classical.choice, Quot.sound; no sorryAx. See COMPILE.txt. Reproduce with matching Mathlib libraries on LEAN_PATH:

    lean --version
    lean -o SupportedCore.olean SupportedCore.lean
