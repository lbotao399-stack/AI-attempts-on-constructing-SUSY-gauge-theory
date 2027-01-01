# NativeWindow verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/009ea498e492c56ce9c1a78fedd4000cc854ed3e) `009ea498e492c56ce9c1a78fedd4000cc854ed3e` contains the reviewed [#2842](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2842) at `97abe44ba3898a7a71d36261dde539de4add6f38` with package tree `646d53baa020e1aeb8be1e2e90da24fff8d753d5`. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of NativeDelay | 4,838 | [NativeDelay receipt](../overlap_native_delay_20270101/RECEIPT.md) |
| NativeDelay | 31 | [MODULES.sha256](../overlap_native_delay_20270101/MODULES.sha256) `dfec30c3c273d9207541b9e7f11579ddfb11066d2d28717faddcd39b22c2db7a` |

All 4,869 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 26 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 92 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 92 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Uniform contacts | 32,186 | Recover both contacts and all reflected matrices, then restrict to every bounded weight space. The all-length comparison at zero is also checked. |
| Massless and averaged | 43,074 | Keep both forms of the scalar input and use the original zero-mass comparison. No prior conversion of averaged to direct data. |
| Fixed measurements | 37,070 | Current limits, scalar and detector, selected Ward and rotation words, and both classes of fixed-alphabet bounds. |
| Independent designs | 38,965 | A common truncation for the fitted maps and their separate replacements. The exterior test uses the physical rows without the charge conclusion. |
| Union | 45,857 | Combined theorem closures counted once. |

## Conditions before and after

The historical [roster.py](roster.py) check in [the log](VERIFIED.txt) tracks the older 24/25 list. The [current four lists](../overlap_level_flow_20270101/RECEIPT.md#four-final-consumers) have **23/24** estimates and **69/65** averaged or **70/66** direct data fields. We compared the IndexRoot and LatticeOpen source directories with [the earlier joint check](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4ec3f643f0c83b6310152b92878b442fc33a2fda). No Lean source in either changed. The additional examples check the two branch tests directly against the current ordered fields and the averaged coefficient type. This is a change of representatives and an exact reformulation of two or three estimates. It does not discharge the physical estimates.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
b1daacda665b5eafaaa0a7e7f4120a982736ce8a123f4d741569502302f7b896  MODULES.sha256
c7a40562da8f04eb7851f6f1b6e23f4f1f086933aead1521619e923ad5b8a0f7  axioms.json
7210b33cee37858fad5ba4b277a5b70e3136501ed8c3eece1809b0ceba39f063  VERIFIED.txt
66e887465ed0676703ca92eb1da478cce6fe3cc262d8cf5c687b47630b238461  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
