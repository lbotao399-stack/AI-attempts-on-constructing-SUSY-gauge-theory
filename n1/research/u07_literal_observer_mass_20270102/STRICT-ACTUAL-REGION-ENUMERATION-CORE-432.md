# Strict exact original finite region enumeration core

Final source git f52ee6578c1630f8f45b1ede38c539c0a67a7514,
SHA256 3e1a31c2a695a793e9e1ca228e1f9f4ee590ade72bd2d39407237c52cd276447.
Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997,
`lean --root=/tmp/u1-formal-jan02 --trust=0 -j1 -DwarningAsError=true -o <object> <source>`.
Exit0, log STRICT-ACTUAL-REGION-ENUMERATION-CORE-432.log,
git da639697dde82b4e298aee1799ee8c84d0b08cdf,
SHA256 ecf26829ba51c3374496ca8a2f070fb2c9d13e2f99d0e609453bd8f0d724cffa.
Object SHA256 dbf0c242e5e73c320e6444575de6cf41ce68a0a25066bd7de83eacde8983cb20.

This is the namespace-isolated exact list/tuple enumeration core
from the actual region producer ActualCorrectedFiniteRegionWordsJan02,
not an import/replay of its full native dependency closure.
The exact original actualOrderedWordsExact/Through and actualFinWordChoices
recursive bodies are preserved. The original empty dependent tuple clause
`[Fin.elim0]` failed Lean4.32 because its result motive is dependent;
the corrected clause `[fun i=>Fin.elim0 i]` preserves the unique
empty dependent function. The first failed run/source is archived.
The original physical source owner also applied this exact correction
at commit 1fa686d69939c74eba49b882e640931d0703f670,
blob 1cf89089b674dd8c9e19cf0fc37a17a5d458b3e9.

Five final named audits nodupFlattenTagged, wordsLength,
wordsExactNodup, wordsThroughNodup, tupleChoicesNodup.
Only propext, Classical.choice, Quot.sound or their subsets.
No sorryAx or suppression of linter warnings.

The actual local region producer enumerates ordered bare/tail words
and one conjugation route per original raw letter with this core.
For distinct actual path/branch labels it gives no duplicate original
ordered words, and no duplicate dependent tuples. Equal numerical
coefficients are irrelevant. Separate exact native path/quad/route
label injection and full local FromKeep inclusion/producer closure
remain necessary. This is a strict isolated finite leaf, not a claim
of full original native source or any U1 score increase.
