# LevelFlow verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3096edebe4e55191ec8ccb6915bf2fd599d761af) `3096edebe4e55191ec8ccb6915bf2fd599d761af`. The [#2829](../overlap_reading_fit_20270101/) tree is `6cc58994c1897cf1a82bede4104ecaece3c242b7`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of ReadingFit | 4,638 | [ReadingFit receipt](../overlap_reading_fit_20270101/RECEIPT.md) |
| ReadingFit | 71 | [MODULES.sha256](../overlap_reading_fit_20270101/MODULES.sha256) `70de5857c72f5ec5464b6cc1351b0cf287a35be5bba57d4d339d7b294b6ebfbc` |

The 4,709 external project modules were reused after input checks.

## Checks

[verify.py](verify.py) compiled 37 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 147 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt all 37 LevelFlow modules serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the exterior condition, the actual charge statement and the unique reference coefficient list, and retains the previous signature examples. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The historical consumers checked by that script have 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

The [live consumers](../lattice_gap_open_20261230/) from [#2817](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2817) have 23 and 24 estimates respectively and ask for `turn` on the physical field map in the data. Their data counts are 69 and 65 or 70 and 66. The separate application proves that condition from the basis comparison. It adds no proof that the comparison holds on the physical map.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. The first test requires the finite sweep and the computed matrices, without the size estimates. The second requires the local blocks, the inverse estimate and the multiplication on the left, without any transfer symmetry. The third follows the basis test back to the projected Wick proof, the ordered step, the filtered emission and the invariant exterior kernel. It excludes the index theorem, charge selection and final consumers. The fourth requires the supported index theorem when applying the result to charge selection. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `matrix` | 14,711 |
| `inverse estimate` | 17,368 |
| `physical basis` | 36,442 |
| `application` | 52,096 |
| All 147 roots with literal support | 52,241 |

The empty-kernel check accepted all 147 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
e5f9af34605217ae6ae86ba33aeb22aace36e31d04efd9b083fdd6824cf0a510  MODULES.sha256
ccbb6cbb65d8b176ccd822b5f0aec6bf59b63482dd97587fe4289310293d192d  axioms.json
533920d1a606e3bbfeb365d944ca690a5b2ee95f9c3be88362367b6f20a8e5c1  VERIFIED.txt
87e7f009d524db7fc2dc811498d43455e97117baf6ba09c3b8ded1aed1f986d5  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```

## Four final consumers

The [IndexRoot sources](../lattice_gap_index_root_20270101/) have tree `935a39cd401019da56cfa04d8ee1fe48e2614c30` at this base. [compare.py](compare.py) checks the data fields and all four binder lists against them. The one change is from `turn` to `columns` on the same chosen map. The charge test is needed at precisely the original point.

[consumer.py](consumer.py) reused the three source and object pairs of the [independent #2823 review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2823#pullrequestreview-6580924867) after checking [INDEX.sha256](INDEX.sha256). It used the 37 verified flow modules and compiled [one application module](LevelRoot/Apply.lean) with the same options. The fresh application object and all seven individual axiom reports agree byte for byte with a separate build. The two stages therefore cover **38 new modules and 154 theorems**.

The [consumer replay](CONSUMERS.txt) checks a 40,707-constant registration proof closure which uses the basis test without the index theorem or a stored `turn` proof. The four final statements each require the original index consumer, charge selection and the supported index proof. Their union with the registrations passed the empty-kernel check on 99,215 constants and the same three standard axioms. Counts overlap both within and between replays.

```text
d636ae52522aa0721fe4f513a55a098aa41ccb343a52f266d9370eee99e13a43  INDEX.sha256
2a2bff8d2136f5212192c290760fe4f5d5d03e8f0d3f24b2fcbc85641512493f  LevelRoot/Apply.lean
bc7d5fd9a406d201022befb1c8205dd33f73c54da80c238a855a324025cd6060  LevelRoot/Apply.olean
7ecaf38dbf410e00126c139f5e3b5705067885f5730640176fb2689dbb8f2ee4  CONSUMERS.txt
```
