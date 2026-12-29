# Mass insertions, absolute flux and local trace contacts

The sign of the marked source depends on the order of the measurement. In the raw convention the source is $-2Q+R$. In field order it is $2Q+R$ with the corresponding change of orientation. The response calculation uses the complete fine Hessian. A separate local calculation retains the terms arising from overlapping mass insertions.

## Proofs and scope

- [U03. The separated equation in a fixed mass chart](01/README.md)
- [Independent computation with the marked spectator and the Haar derivative](Mass/README.md)
- [U05. The fine response and its absolute plateau](40/README.md)
- [Energy selection on two different intervals](Energy/README.md)
- [U13. The profile-dependent kinetic trace](42/README.md)
- [Five tests on a specified completed insertion](Trace/README.md)

The eight-slot sign example is an algebraic test. The physical link calculation uses the supported flow with its own hypotheses. A collar argument determines $m=\widetilde m$. Their vanishing uses the P/A energy input after the prescribed selections. The energy note shows why using one measure for both intervals can fail.

The direct coefficient $4h^{-2}$ applies to the same-chirality bare pair and a constant trace profile. Opposite chirality leaves the crossed contraction. Re-fitting the probes adds derivatives of both probe rows. Actual integrated response estimates, overlap control and the physical registration of the fitted rows are additional work.

## Reproduction

Import `XuGap.PhysicalWardMeasurements` to load all 57 new proof modules. The [declaration list](declarations.tsv) maps checked names to their modules. The [replay record](REPLAY.md) includes the source lock, commands and audit counts. Analytic steps in the notes have the status stated there. The kernel checks only the Lean statements with their displayed hypotheses.

## Provenance and review

This is a contribution to [task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) on the November construction route. The operator is Shaoyang Guo (`guoshaoyang-pku`). GPT-6.3 Astra assisted with proofs, source checks, Lean development and integration. Dot and Gemini contributed research leads. The public source inventories retain the original file identities and line ranges. Candidate notes supply no hypotheses.

Separate Astra reviews derived the marked source directly, audited the absolute flux input and distinguished a specified null representative from its image under a comparison map. The arguments identifying the physical flows and the interval restrictions are written proofs.

No change to any milestone or diagnostic is requested.
