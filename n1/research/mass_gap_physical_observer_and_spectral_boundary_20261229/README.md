# Physical observation and sharp spectral boundaries

Which low modes are hidden from a retained observation, and how much can a moving spectral boundary cost? These are distinct estimates on the four-axis antiperiodic overlap regulator. The first uses a common linear completion at a fixed kinetic threshold. The second keeps both ordered labels of a crossing and the original vacuum normalization.

## Proofs and scope

- [U07. Exact threshold test and a sufficient finite-window certificate](Observer/README.md)
- [U09. Occupancy of a punctured boundary strip](Cofactor/README.md)
- [U09. Signed near and far response under physical twists](Response/README.md)
- [Separate mathematical review, including counterexamples and normalization checks](Review/README.md)

The fixed-threshold test includes singular output maps and equality modes. The finite-window budget is sufficient only. The regular edge sum tends to zero uniformly over finite cut lists **at fixed regulator**. At a tied endpoint the comparison freezes the terminal mask in both weights. The far bound retains the covariant derivative of the selected generator.

A trajectory estimate would still have to control the physical observation cost, the moving-cutoff error after division by the original partition function, the defect for the chosen transport, and the singular and contact contributions on the same histories. These statements give neither a full U07/U09 estimate nor disappearance of the all-low correlation.

## Reproduction

Import `XuGap.OverlapObserverBoundary` to load all 33 new proof modules. The [declaration list](declarations.tsv) maps checked names to their modules. The [replay record](REPLAY.md) includes the source lock, commands and audit counts. Analytic steps in the notes have the status stated there. The kernel checks only the Lean statements with their displayed hypotheses.

## Provenance and review

This is a contribution to [task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) on the November construction route. The operator is Shaoyang Guo (`guoshaoyang-pku`). GPT-6.3 Astra assisted with proofs, source checks, Lean development and integration. Dot and Gemini contributed research leads. The public source inventories retain the original file identities and line ranges. Candidate notes supply no hypotheses.

A separate Astra review examined the mathematical arguments and the earlier module reports. It identified the distinction between a reducible background and a parallel generator, and the endpoint tie convention. Both changes are incorporated above. The subsequent combined replay is recorded separately.

No change to any milestone or diagnostic is requested.
