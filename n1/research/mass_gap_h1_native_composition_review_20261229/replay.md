# Replaying the conditional composition

The [review](README.md) fixes Git commit `a994999b3920537b5002fc89e3e3beb09e5826ae`. [The verifier](verify_review.py) reads that commit with `git cat-file`. The current tree can contain later extensions. The proof directory and its manifest are taken together from the frozen revision.

## Commands

Use a clone containing that commit and Python 3.9 or newer. From the repository root run

```bash
d=n1/research/mass_gap_h1_native_composition_review_20261229
python3 -I -B -W error "$d/verify_review.py" --sources-only
python3 -I -B -W error "$d/test_review.py"
```

The first command checks the original verifier, lock, tree of imports and named declarations. The tests include an altered proof file, forbidden dependencies, missing and duplicate reports and a disconnected reference graph.

For the full replay, use Lean 4.19.0 `6caaee842e94` and built package libraries under `n1/research/mass_gap_formal_20261227/.lake/packages`. Mathlib is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [manifest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a994999b3920537b5002fc89e3e3beb09e5826ae/n1/research/mass_gap_formal_20261227/lake-manifest.json) pins the remaining revisions. The script checks each package HEAD and excludes existing project libraries on that search path. Use a trusted, matching package build.

```bash
work=$(mktemp -d)
python3 -I -B -W error -u "$d/verify_review.py" --jobs 2 --out "$work/proof"
```

This builds the source closure in a new root with a single thread per Lean process and `--trust=0`. A separate temporary root then imports the result, checks [Compatibility](Compatibility.lean) and runs [ProofReferences](ProofReferences.lean). To repeat the inspection with a **trusted** prior replay, use

```bash
python3 -I -B -W error -u "$d/verify_review.py" --audit "$work/proof"
```

The inspection checks the original source bytes, the presence of objects, every report, the single-import input and output, then compiles the review files again. Reusing a local object trusts that object's provenance. Use the fresh build to establish that provenance independently.

## Results on 29 December 2026

| Check | Observed |
| --- | --- |
| Original [source manifest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a994999b3920537b5002fc89e3e3beb09e5826ae/n1/research/mass_gap_h1_native_point_transfer_20261228/sources.json) SHA-256 | `a225276ee9c47b584468b03dc1ed49988808c0d4e46152dd4cae9e7bf8ea4162` |
| Source modules in a fresh root | 2,047 |
| Distinct original axiom reports | 7,403 |
| Names repeated after importing `D4Bridge.PartnerGap` | 1,171 |
| Repeated report SHA-256 | `6a19c9b182a2702911f08530667598e7ce16c4fb9fe36055ac9ffcbab03fa08a` |
| Review applications | 3 plus a check of the original stress realization |
| Project declarations reached from seven roots | 12,834 |
| Project declarations reached from `official_signature` | 10,816 |
| Ordered reference paths checked | 24 |
| Sorted project value adjacency, SHA-256 | `e16508d508a154972802621d4250a52c6fcae9491dc051af9f6155e92c3c9c0f` |

The first clean build ran the pinned [driver](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a994999b3920537b5002fc89e3e3beb09e5826ae/n1/research/mass_gap_h1_native_point_transfer_20261228/verify.py) with two jobs. All 2,047 modules compiled. The single-import repeat reached the driver's 5,400 second timeout. I restaged the expected sources and checked all 7,403 reports, then repeated the identical public Lean command with a 21,600 second allowance. The output matches the [published digest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a994999b3920537b5002fc89e3e3beb09e5826ae/n1/research/mass_gap_h1_native_point_transfer_20261228/REPLAY.md). The review driver defaults to this longer limit by changing the timeout alone in a temporary copy. Use `--lean-timeout 5400` for the unmodified driver. The three review applications, type comparison and reference tests passed against the completed replay. The allowed axiom set throughout is `propext`, `Classical.choice` and `Quot.sound`.

## Reading the reference checks

The inspector compares the two types with Lean's `Expr.eqv`. It then walks constants in declaration values (including proof terms) inside the frozen project modules, plus the three applications. It inspects the native current route, the official target and the alternate proof separately. The traversal includes auxiliary declarations and stops at package boundaries. Expressions in declaration types alone do not add edges. The report prints each path with its intermediate nodes.

The new proof must avoid both `XuGap.MultipletChart.gap_from_continuum` and `XuGap.NativeSchwartz.gap_from_continuum_currents` throughout its own reachable set. The remaining tests require specific ordered paths. For example, the native point-limit branch must pass through the actual profile rate and original decay to `low_zero`, and the separate obstruction branch must use the norm-lower-bound witness. An edge establishes a reference in the compiled value. It cannot certify that a physical condition is true, or that a referenced hypothesis is logically necessary.
