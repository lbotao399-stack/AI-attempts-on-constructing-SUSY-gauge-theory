# OrderedIndex verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Source pin](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ed05f3cf30de77d54cb9e6c77b5406193dbc2cb5) `ed05f3cf30de77d54cb9e6c77b5406193dbc2cb5`. [#2780](../overlap_lattice_character_20270101/) has commit `70d6fd54658663d27f88b85b001a9d4982120547` and tree `08afe406d05102298ec0ddca60457c7926672862`. The tree is identical at merge `a252310359ab1f31cc3ab0cd55f551075061106d`, at this source pin and at the [release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bc3a461517452a8d74e0997fd662a673c855a8ce) `bc3a461517452a8d74e0997fd662a673c855a8ce`. The [preceding receipt](../overlap_lattice_character_20270101/RECEIPT.md) specifies the production sources, the fitted-trajectory inputs and the earlier object manifests.

There are 4,335 inherited project modules.

| Inputs | Modules | Identifier |
| --- | ---: | --- |
| [Original inputs through FrameRotations](../overlap_lattice_character_20270101/verify.py) | 3,815 | Checked again by [verify.py](verify.py) |
| [LatticeCharacter](../overlap_lattice_character_20270101/MODULES.sha256) | 55 | `235afd904cb259925a7e2683ca2b71e304ddc1ab31f609a9a9f53dd7dbb3c5fe` |
| [Finite measure, Ward and PairedWords](FINITE.tsv) | 465 | `1de7f457026e069952606b68f906a41e149a3949e9281f25277a9715e2b28943` |

The finite extension has 167 XuGap and 298 PairedWords modules. The manifest records module name, source digest, object digest and repository path in that order. It includes upstream modules used by the prior Ward work. I compiled 328 objects and reused 137 after matching their sources. The finite preparation check found 20 distinct shared parents. After the lock was made I ran [finite.py](finite.py) with `--cache` on this collection. It verified 465 sources and 465 objects, reusing all of them. The no-cache route in the [reproduction recipe](README.md#reproduction) is provided for an empty build directory. I did not rebuild the entire library.

## Verification

[verify.py](verify.py) staged the inputs and built every packet module. [repeat.py](repeat.py) used a fresh packet directory, a separate serial traversal and the same checked upstream objects. Both used `-j1 --trust=0 -DwarningAsError=true`. The two runs agree byte for byte on all 52 triples of source, object and individual report. The first run also built the joint import and matched all 192 reports to the individual ones. Only `propext`, `Classical.choice` and `Quot.sound` occur.

[Audit.lean.in](Audit.lean.in) checks the finite selection law, the map construction, the signed criterion and the programme applications. [roster.py](roster.py) compares the original and replacement interfaces. The exact-zero and residual estimate counts remain 24 and 25. The averaged and direct data counts remain 68 and 69 at zero and 64 and 65 in the residual regime. These are syntactic comparisons at the declared interface. Neither a replacement nor a sufficient condition certifies the interacting estimate.

## Proof dependencies

[replay.py](replay.py) uses the repository's empty-kernel checker and the selector contributed by @chidafenxiaogui-alt in #2302. The first ten groups separate field order, the first possible insertion, the centered correction, the general and matched criteria, the finite count bound, coefficient projection, filtration, supply and the converse. Four further checks follow the final consumers. In particular the forward implications may not import pointwise divisibility or eventual escape as proof ingredients. Counts include type and proof dependencies, with overlap between groups.

| Group | Constants in proof closure |
| --- | ---: |
| `order` | 36,666 |
| `first` | 36,883 |
| `centering` | 41,762 |
| `arbitrary` | 44,182 |
| `counts` | 42,927 |
| `matching` | 43,178 |
| `coefficients` | 25,890 |
| `filtration` | 29,822 |
| `sufficient` | 44,754 |
| `converse` | 76,029 |
| `OrderedIndex.final_of_open_index` | 97,479 |
| `OrderedIndex.final_of_massless_index` | 97,500 |
| `OrderedIndex.final_of_open_averaged_index` | 97,522 |
| `OrderedIndex.final_of_massless_averaged_index` | 97,543 |
| All 192 roots with literal support | 97,966 |

The empty-kernel check accepted all 192 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
d95930f1d0b0efbf3c4dd67471c9b8673c8658a1a8ee871c5c9c1fdfa0f5f2a5  MODULES.sha256
1c5269769a623c5ad84bb882604a943cdc3c67a342cf640d7a32091e091033e3  axioms.json
b25a59858e20ce33b081e8968abc742233f1942fbfebec0777670d563774227e  VERIFIED.txt
a75aca3b0d99a0b32022c9515522ffc4d7bbe539f8799ce902b9a5baa50eeb7b  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
