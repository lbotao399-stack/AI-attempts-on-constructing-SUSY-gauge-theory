# Verification of the finite lattice stress test

This is a conditional U13 contribution for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`. The [entry](StressSamples/Result.lean) imports all 16 new modules. The parent is the [countable Euclidean window](../lean_stress_local_words_20261230/REPLAY.md) at `3d1109b3c872d4017a68e4c477f401e14b303a18`. Its complete closure of 2,183 project modules includes the original lattice statements and 26 modules of `StressReadings`.

[verify.py](verify.py) locks the parent's checker and manifest, validates the [16 sources](SHA256SUMS), verifies local reachability and matches each authored declaration to a direct axiom query. The 125 queries cover 80 theorems, 41 definitions, two structures and two abbreviations. Generated auxiliary statements are excluded.

## Reproduce

With Python 3.9 or newer, Lean 4.19.0 and the packages in the [shared manifest](../mass_gap_formal_20261227/lake-manifest.json), run from the repository root. The first invocation checks sources, the second builds 2,199 project modules in a new directory and the third verifies a recorded build with a new aggregate import.

```sh
p=n1/research/lean_stress_window_errors_20261230
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/window-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/window-build" \
  --receipt "$PWD/window-build/parents.tsv" --out "$PWD/window-audit"
```

The default library lookup checks the installed revisions with the [common helper](../mass_gap_h1_native_point_transfer_20261228/verify.py). An independently provisioned tree can supply the absolute `--lean` executable and repeated `--library` paths. In that mode the caller is responsible for the external versions. A recorded run compares the source and object inventory against the separately retained parent receipt. Such a check is meaningful only with a trusted receipt. A separate parent root may be passed as `--parents`. This mode requires its staged Lean sources as well as its objects.

## Run performed

Lean 4.19.0 commit `6caaee842e94` compiled each of the 16 new modules on Linux CPU under `-j1 --trust=0`. The build reused the parent archive with matching source and object hashes for all 2,183 modules. Each local build key covered its source and direct local import objects. Recorded mode checked the parent inventory, each local source and its direct report, then imported `StressSamples.Result` in a separate process. All 125 aggregate queries passed with only `propext`, `Classical.choice` and `Quot.sound` allowed. There was no second compilation of the parent closure.

Eleven negative checks on temporary copies rejected a hole, an extra axiom, a missing, duplicated or renamed report, a diagnostic, source drift, a forbidden declaration, a missing query, a disconnected file and an altered parent digest. These exercise the checker. The Lean proofs establish the conditional statements.

| Recorded file | SHA-256 |
|---|---|
| `SHA256SUMS` | `c2cb49763b190a79f83857826f42b77056ba4c5a1463e3537db43f7940bc5a43` |
| `verify.py` | `c69c860083f21632de6d1e2c4a7aecf4233abb53004aa41ff3e0dc0768b11185` |
| `parents.tsv` | `d0e7bb719e4e445038cd8790dabdc644a4fe5215724562b38c41afc73dc7e551` |
| `local.tsv` | `ffefe2cdfdab1a9f7d86268851cfd0f7a098dc35141adad7b7e0f1b9354f1372` |
| `Audit.lean` | `2b6754aef679f83ac7ee1b044619d8e9923341c1f5092bbd549af61827cbb205` |
| `Audit.log` | `12151c0b4997fea0367dfa3a8e9bf3390be1cd5f85a6f69cfc7aa491640c2f5f` |

The run-specific inventories include binary hashes and need not be portable between build environments. The source closure, declared names and allowed axioms are checked independently of those binary hashes.
