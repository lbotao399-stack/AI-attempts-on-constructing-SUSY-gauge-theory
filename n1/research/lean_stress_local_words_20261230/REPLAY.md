# Verification of the stress translation tests

This package follows [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`, for the conditional U13 stress node. The [entry](StressReadings/Result.lean) imports the entire package. There is no change to the construction or mass gap scores.

## Inputs and coverage

The source base is `a5be76564d7d208788adb009d29442c76077a631`. All 2,157 imported project sources match the integration base `da1155faea6d598681fdd85b4be2b59e2b0ada2b`. The principal inputs are [StressFromWords](../lattice_gap_statement_20261229/Map/StressFromWords.lean), [SectorNodes](../lattice_gap_dag_20261229/LatticeDag/SectorNodes.lean), [the tube checks](../lattice_gap_statement_20261229/LatticeGap/Checks/Tube.lean), and the [original programme](../lattice_gap_statement_20261229/LatticeGap/Nodes.lean).

[verify.py](verify.py) checks the graph reachable from `StressReadings.Result` and the [local source lock](SHA256SUMS). The upstream digest is over the sorted module names, one per line with a tab and the lowercase SHA-256 of the source, terminated by LF. An edited dependency, change to the closure or detached local proof file fails the check. The 168 query names are the 114 theorems, 41 definitions, nine abbreviations, two structures and two named instances written here. Generated projections, constructors and auxiliary declarations are excluded from that count.

## Reproduce

With Python 3.9 or newer, Lean 4.19.0 and the built packages in the [shared manifest](../mass_gap_formal_20261227/lake-manifest.json), run from the repository root. The first command after the assignment only checks sources. The next builds the 2,183-module closure in an empty directory. The last command tests a second import of those objects.

```sh
p=n1/research/lean_stress_local_words_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/stress-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/stress-build" \
  --receipt "$PWD/stress-build/parents.tsv" --out "$PWD/stress-audit"
```

The default library lookup checks the installed revisions with the [common helper](../mass_gap_h1_native_point_transfer_20261228/verify.py). An independently provisioned tree can supply the absolute `--lean` executable and repeated `--library` paths. In that mode the caller is responsible for the external versions. A recorded run compares the source and object inventory against the separately retained parent receipt. Such a check is meaningful only with a trusted receipt. A separate parent root may be passed as `--parents`. This mode requires its staged Lean sources as well as its objects.

## Run performed

On Linux CPU, Lean 4.19.0 commit `6caaee842e94`, each new module was compiled from source with `-j1 --trust=0`. We checked the source and object hashes for 2,139 modules from the shared build and five from the earlier lattice source work, and compiled the remaining thirteen parents. Each local build key included the local source and its direct local import objects. The recorded mode then verified the parent inventory, the 26 sources and their reports, and ran a separate Lean invocation on `Audit.lean` importing the single entry with 168 explicit queries. The report contained all 168 names with only `propext`, `Classical.choice` and `Quot.sound` allowed. No cold rebuild of the 2,144 reused parents was performed here.

Eleven negative checks on temporary copies rejected a hole, an extra axiom, a missing, duplicated or renamed report, a diagnostic, source drift, a forbidden declaration, a missing query, a disconnected file and an altered parent digest. These exercise the checker. The Lean proofs establish the conditional statements.

| Recorded file | SHA-256 |
|---|---|
| `SHA256SUMS` | `ae8fd8b5c15af8f54d3224b72fe175d85defde66a5162a5d6a26792eab5c577c` |
| `verify.py` | `b7585b73934a63cec6d4aa52cb9e27487c48893ee9afe250ea44c66e66e75213` |
| `parents.tsv` | `132811efe818ebbc553489ef14384aeae69cc3a749e9b4f3ad0e77d0264f7340` |
| `local.tsv` | `2309dce5181f5b11f43aa1180a685371d70f0a7f4df7887bf74b6c35c7d2202d` |
| `Audit.lean` | `7fa7cd404686a7458bd9476401cc2dfbf562c051daea93fadf8adcf2b4ae2be9` |
| `Audit.log` | `b2c48b6d311810e17243f4df9199b8ecdbe98b744682fbb8b31d4c0f1ba8a7c5` |

The run-specific inventories include binary hashes and need not be portable between build environments. The source closure, declared names and allowed axioms are checked independently of those binary hashes.
