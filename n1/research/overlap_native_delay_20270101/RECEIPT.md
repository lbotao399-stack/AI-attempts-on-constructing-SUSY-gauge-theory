# NativeDelay verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/751228c6c3be1c34872626df00ca3678eba18b0d) `751228c6c3be1c34872626df00ca3678eba18b0d` contains the reviewed [#2840](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2840) at `6a908bd347b04d99de1b3b6e764d51d3603a97ee` with package tree `756a7c5897ab7dabb598d681c0771c8c73b1f78c`. The preceding merge is `8f2ffa095b71af05d7f0aa3791caa8fa3eafcd88`. The release base also contains the unrelated research directories and index of #2841. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of NativeBound | 4,805 | [NativeBound receipt](../overlap_native_bound_20270101/RECEIPT.md) |
| NativeBound | 33 | [MODULES.sha256](../overlap_native_bound_20270101/MODULES.sha256) `06765d0cb5e446bf0c9b2131d7c5658b2f95c8b105d760c6e14d7957af65362b` |

All 4,838 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 31 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 114 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 114 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Uniform prices | 32,730 | From individual periods to one map and back, including the slot and symmetry equivalences. No physical turn estimate or character. |
| Period panels | 37,308 | Apply the individual-period input bounds to inactive and active cells with a common cutoff. No period-uniform schedule assumption. |
| Transfer | 35,539 | Ordered words, contacts, reflection, many fields, mass comparison and the lattice limit. No construction of a new fitted map used here. |
| Weight windows | 35,622 | The simultaneous projection and the counterexample on powers of the curvature square. |
| Physical selection | 53,008 | The selected row, integrated fit, charge application and the two ordered maps. No final character or existence statement. |
| Union | 53,351 | All theorem closures, counting overlapping dependencies once. |

## Conditions before and after

The historical [roster.py](roster.py) check in [the log](VERIFIED.txt) tracks the older 24/25 list. The [current four lists](../overlap_level_flow_20270101/RECEIPT.md#four-final-consumers) have **23/24** estimates and **69/65** averaged or **70/66** direct data fields. We compared the IndexRoot and LatticeOpen source directories with [the earlier joint check](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4ec3f643f0c83b6310152b92878b442fc33a2fda). No Lean source in either changed. The witness checks use the current slots, two contact orders and charge implication. In particular #2840 has entered the construction at a single period, without supplying the actual coefficients of an interacting history. The input lists and their data conditions remain unchanged.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
dfec30c3c273d9207541b9e7f11579ddfb11066d2d28717faddcd39b22c2db7a  MODULES.sha256
b9e3d5301e18d857bc07a11bc618feb15b3a60be87945a468e8a2b1991ab570a  axioms.json
ed2cdfc014657743c416145ed7edae024852cddbd89340a04da3196815bc183e  VERIFIED.txt
8949b147d3f288c36722383080d61e61a910bf4076a6b20fe62b548e5140aacf  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
