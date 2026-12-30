# D12: original central probability law and local words

Issue #305. Exact adoption source `np-D12-supported-selection-adoption-dec27.md` §3, blob `f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5`. Uses `SectorAssembly.lean` (#1821) without choosing another measure, compact set or selected point.

For the original measure μ and its coordinate map F, the density on the original space is the inverse pushforward mass times the indicator of the preimage of the chosen neighborhood. The weighted original measure is exactly the normalized restriction on that preimage. Its pushforward is exactly the localLaw constructed by the selected-sector theorem. Change of variables identifies word expectations. The final theorem says that every such original weighted law is a probability and that all fixed countable measurable word expectations converge on the one sequence of neighborhoods selected by the previous theorem.

This is the measure-law part of the original vector-state argument. The central multiplier as a bounded operator on the physical Hilbert space, graph domain and invariance laws, and construction of the actual physical decomposition remain separate. No claim of norm convergence, unconditional existence or mass gap; no grade change.
