# Independent scope reviews of the six remaining source directories in PR #1589

Six separate GPT-6.3 Astra AI reviewers examined the [frozen source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1589) at [5fa31f374](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5fa31f37472214c21bc8ca203415ab587ebfae4b). Each accepted the finite or explicitly conditional conclusions in its assigned directory. The reviewers belong to the same model family as the assisting proof writer. These are static mathematical reviews. Maintainer acceptance, an independent Lean build and any distinct-family scientific decision are separate steps.

Shaoyang Guo (@guoshaoyang-pku) is the operator and contributor. GPT-6.3 Astra assembled this index and the batch checker. Task [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap, U1 research. No grade or change of physical hypotheses is proposed. The [earlier review](../mass_gap_u1_1589_reviewed_three_packets_20261229/REVIEW.md) covers three other directories already integrated on main.

## What was checked

Every source link in this table opens the reviewed revision. Each review has a sibling `SOURCES.tsv` listing the source paths, Git objects and SHA-256 digests. Proof counts exclude one import-only file per directory.

| Review | Frozen source | Files | Proof modules | Axiom queries | Source records |
|---|---|---:|---:|---:|---:|
| [Signed transport and local variation](Transport/PEER_SCOPE.md) | [daf56f277](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_signed_transport_and_local_variation_20261229) | 57 | 38 | 323 | [137](Transport/SOURCES.tsv) |
| [Pressure and connected expansion](Pressure/PEER_SCOPE.md) | [2276aa2e4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_charged_comparison_and_connected_expansion_20261229) | 80 | 53 | 255 | [169](Pressure/SOURCES.tsv) |
| [Coincident and separated Ward measurements](Ward/PEER_SCOPE.md) | [6518d24a3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_coincident_and_separated_ward_measurements_20261229) | 76 | 57 | 478 | [335](Ward/SOURCES.tsv) |
| [Insertions and contacts](Insertions/PEER_SCOPE.md) | [add984459](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_local_insertions_and_contact_bounds_20261229) | 61 | 43 | 274 | [181](Insertions/SOURCES.tsv) |
| [Slots and spectral boundaries](Spectra/PEER_SCOPE.md) | [3ba56ce0e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_physical_pair_slots_and_boundary_spectra_20261229) | 58 | 37 | 247 | [132](Spectra/SOURCES.tsv) |
| [Mass flux and magnetic readings](Endpoints/PEER_SCOPE.md) | [68fa22e69](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_mass_flux_and_sharp_magnetic_readings_20261229) | 41 | 22 | 111 | [151](Endpoints/SOURCES.tsv) |
| **Total** | | **373** | **250** | **1,688** | **1,105** |

## Corrections and limits of use

- **Transport.** Each row of `declarations.tsv` records the requested name and the module issuing the query. Some names were declared in a different module. The final section of the review gives the missing field references. The repair estimate requires a common record including negative tests and a P-side envelope.
- **Pressure.** The review supplies the missing comparison and floor references. The signed primitive bound applies before the missing all-order sum. The two vacuum laws still need their own comparison.
- **Ward.** The run queried 478 names, of which 477 were declared in this directory. The last [query in Sprint01WardReadout](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5fa31f37472214c21bc8ca203415ab587ebfae4b/n1/research/mass_gap_coincident_and_separated_ward_measurements_20261229/XuGap/Sprint01WardReadout.lean#L44-L47) checks the upstream `XuGap.ActualU03WardMass948.wardMass`. Read “new names” in the frozen log as query targets. Probe-first RAW order gives the opposite source with coefficient −2. Absolute mass zero needs the independent P/A energy selection on the same sequence.
- **Local contacts.** The independent raw-component strengthening needs the additional estimate (E). The quarter coefficient uses the specified dimensionless scaling. The review distinguishes the exact unpaired set from a designated subset and identifies stale descriptions of the source registers.
- **Spectra.** Keep the critical-angle endpoint separate because the displayed quotient degenerates there. The sharper band argument retains both trial columns and the small-shift condition. Evaluation at a fixed terminal link still requires control of that section of the integral.
- **Endpoints.** The energy selection checked in Lean uses the inner interval after taking the cutoff limit at fixed period. The full-interval argument and the narrower magnetic comparison in this version are written proofs. Realizing the common band, energy and Ward data remains a physical input.

The reports retain counterexamples, exact source locations and proposed wording. Reproduction commands use the repository root. The Ward checker compares its reconstructed register in memory so that the archive remains read-only.

## Reproduce the inventory

Use a clone with the exact Git object available. If necessary, fetch the pull request ref and check that the reviewed commit is present. The file checks run without switching branches.

```sh
git cat-file -e 5fa31f37472214c21bc8ca203415ab587ebfae4b^{commit}
p=n1/research/mass_gap_u1_frozen_six_reviews_20261229
python3 -I -B -W error "$p/verify.py" | diff -u "$p/STATIC.txt" -
```

The checker walks each entry's module graph, verifies source digests in the locks and the six registers, checks coverage of the entire frozen trees and matches the `#print axioms` requests to their tables. It also checks that a module used by multiple locks has identical bytes. Totals across locks count shared dependencies repeatedly. The 1,824 locked occurrences represent 1,228 distinct module names. Older donor tables inside the reviewed directories sometimes cite historical progress files. The reviews identify differences from the frozen revision and separate them from the mathematical inputs.

This inventory neither runs Lean nor authenticates a build from a file count. The individual reports identify where an argument is analytic, what the recorded Lean checks cover and what remains open.
