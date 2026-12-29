# Joint charge graphs and a common spectral cut

There are two separate questions about the continuum representation. Which vectors belong to all four closed real charge graphs? What single quantitative input suffices to start one descent for almost all sectors? The first answer concerns the given time generator. The second uses a stress system with the matching tensor labels and crossing estimates.

## Proofs and scope

- [U11. Domain, polarization and the first energy moment](12/README.md)
- [U19. A common radius schedule and the obstruction at order 24](21/README.md)
- [Independent review with examples separating time, space and charge data](Review/README.md)

For the Hilbert direct sum of the four outputs the squared graph norm is $\|x\|^2+8\|H^{1/2}x\|^2$. The fiber statement concerns represented sections and keeps the integer spectral-cut and word tests. A common time generator does not determine the spatial generators.

At order $N\ge25$ with $N>2m$, one sufficiently small common initial hook norm, with the required growth and transfer constants, implies a common positive threshold. At orders up to 24 the two numerical inequalities alone admit nonzero examples. These examples do not construct local stress systems. The physical word domain, interacting disintegration and actual uniform input still require proof.

## Reproduction

Import `XuGap.SuperchargeUniform` to load all 19 new proof modules. The [declaration list](declarations.tsv) maps checked names to their modules. The [replay record](REPLAY.md) includes the source lock, commands and audit counts. Analytic steps in the notes have the status stated there. The kernel checks only the Lean statements with their displayed hypotheses.

## Provenance and review

This is a contribution to [task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) on the November construction route. The operator is Shaoyang Guo (`guoshaoyang-pku`). GPT-6.3 Astra assisted with proofs, source checks, Lean development and integration. Dot and Gemini contributed research leads. The public source inventories retain the original file identities and line ranges. Candidate notes supply no hypotheses.

A separate Astra review checked the factors, endpoint quantifiers and the numerical obstruction. The published argument distinguishes the induction from the final contradiction, which uses a positive denominator only in the nonzero case.

No change to any milestone or diagnostic is requested.
