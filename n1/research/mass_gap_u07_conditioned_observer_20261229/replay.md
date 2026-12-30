# Checking the conditioned-observer estimates

Run from this directory in a full checkout with
[the input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ad7c7d4ac7a587278ebce5f56ebdf216b4cafb65)
available in Git. Use the pinned Lean toolchain with the
packages of [the sibling XuGap project](../mass_gap_formal_20261227/lake-manifest.json)
built in its Lake package directory.

```sh
python3 -I -B -W error -u check_exact.py
python3 -I -B -W error -u verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 2 --out /workspace/scratch/dd-formal-2
```

Choose a new directory for `--out` or leave that option off
for a temporary build. The [verifier](verify.py) checks
Git IDs and the import closure and emits a manifest of source
hashes, imports, cited repository inputs and public queries.
It verifies the package revisions and runs the individual
checks and a combined public import in a clean build root.
It never updates the graded XuGap project.

## Coverage

The sources are the exact dependency closure of
[MovingTheorem](../overlap_adjoint_20261205/MovingObserver/MovingTheorem.lean)
and [Condition](../mass_gap_u07_complete_source_rank_20261229/Condition.lean)
and the local `PairObserver` modules. No dependency source
is rewritten. There are 198 inherited modules with 1,203
queries, and 74 new modules with 330 queries. The combined
import at [Recovery](Recovery.lean) checks all 1,533 again.
The clean individual and combined runs both passed.
A separate check compared each staged source with the manifest,
the local files with their staged copies and every individual
report with the joint output, including the axiom allowlist.
The toolchain is Lean 4.19.0 at `6caaee842e94` with
`-j1 --trust=0`. The axiom allowlist is `propext`,
`Classical.choice` and `Quot.sound`. The inherited
`XuGap.ActualU2GWAlgebra` emits one tactic suggestion.
The parser admits that exact message at the start of
that module only.

| SHA-256 input | Digest |
| --- | --- |
| 271 cited repository paths and Git IDs | `1924d6152c351fdd197f33c0247b6ac1556e3c180bb69b9ffff1a34d494868b5` |
| Dependency sources | `ec2a45de4dcbc94929fab31129952ec91e085b469ebfd387828aabdde76bb2d2` |
| Full manifest | `2791e4c061b4c23fd2ae1f1b8b8a05a2b486ef5e7dbeaef594a1957fbdc57c86` |
| Sorted public reports | `66168dab7b0bcc2ce184fe9b63b0acdf97b3d6917fc522a9a3150509d678c97a` |

[Exact arithmetic](check_exact.py) passed 7,928 checks
in 91 groups. They include paired deletions and extensions
at both determinant signs, zero weights, the new compressed
kernel, the difference between a hidden gap and a low
angle, rank equality after imposing occupied rows, 258
filtered displacement inequalities and 68 regularized
readings. Eight attain the half-gain bound. Eight malformed
replay cases are rejected.

## How to read the formal claims

| Start | What is used |
| --- | --- |
| [Catalog](Catalog.lean), [PairCost](PairCost.lean) | The two determinant evaluations on positive tags, a complete coordinate frame, the original inverse and the circle relation |
| [Graph](Graph.lean), [Conclusion](Conclusion.lean) | The actual constrained equation, original low projection, angle and kinetic bounds, and common normalized reading |
| [Stage](Stage.lean), [Eligible](Eligible.lean) | Bounds for the original good event, finite tag moments and source weights |
| [NativeCost](NativeCost.lean), [Integrate](Integrate.lean) | Actual independent height projections, operator and row comparison bounds, scalar envelopes on the stated measure |
| [FinalView](FinalView.lean), [Recovery](Recovery.lean), [ViewLaw](ViewLaw.lean) | Additional paired rows and comparison data, filtered bounds, regularized recovery and integral hypotheses |

The sign of the determinant perturbation from the ordered
Pfaffian, identification with the projected skew kinetic
spectrum, iteration in Reconstruction §4 and the path
measure estimates in Application are written proofs. The
replay does not discharge the original interacting
trajectory hypotheses.

Independent review is requested for the deletion and
addition signs, the two distinct observer assumptions, the
odd normalization and the placement of the two heights
outside the residual matrix.
