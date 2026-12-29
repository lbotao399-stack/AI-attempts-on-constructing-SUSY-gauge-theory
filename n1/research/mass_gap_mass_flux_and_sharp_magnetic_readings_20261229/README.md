# Two-interval energy selection and the magnetic gap from two readings

The first estimate uses both neutral columns of the original periodic magnetic reference. Pairing gives a lower bound of $16\epsilon/(25n)$ for two minimum norm ratios of the same final graph. The second estimate uses the original two integration intervals to control the energy and the Ward flux on the same sequence.

## Proofs and scope

- [U14 and U17. Magnetic gap and the ordered small-shift limit](78/README.md)
- [Measured endpoints at fixed displacement](Response/README.md)
- [U05. Two intervals and the common displacement](80/README.md)
- [Full-interval extension after the cutoff limit](Full/README.md)

The finite grid theorem assumes a supplied band in the specified patch. The sharp leading coefficient $1/\sqrt2$ concerns the ordered regime in the proof. The energy construction first passes to the analytic limit at each fixed period. The Lean selection in this package uses the inner interval. The full-interval extension is an analytic argument. Both applications still need the indicated physical data, including the common selections, the interacting comparison, and the Ward measurements.

## Reproduction

Import `XuGap.SharpMagneticReadings` to load all 22 new proof modules. The [declaration list](declarations.tsv) maps checked names to their modules. The [replay record](REPLAY.md) includes the source lock, commands and audit counts. Analytic steps in the notes have the status stated there. The kernel checks only the Lean statements with their displayed hypotheses.

## Provenance and review

This is a contribution to [task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) on the November construction route. The operator is Shaoyang Guo (`guoshaoyang-pku`). GPT-6.3 Astra assisted with proofs, source checks, Lean development and integration. Dot and Gemini contributed research leads. The public source inventories retain the original file identities and line ranges. Candidate notes supply no hypotheses.

Separate reviews checked the magnetic adjoint signs, the shared delay, the energy denominator and the order of limits. The supplementary arguments specify which estimates use the measured pair and which need the prescribed common analytic limit.

No change to any milestone or diagnostic is requested.
