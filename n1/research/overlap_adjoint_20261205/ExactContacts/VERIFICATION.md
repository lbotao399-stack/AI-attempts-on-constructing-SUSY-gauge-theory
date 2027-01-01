# Replay and review boundary

The target is Lean 4.19.0, commit 6caaee842e94, with the package revisions in [the project manifest](../../mass_gap_formal_20261227/lake-manifest.json). Use Python 3.10 or later. Prepare a Lake environment with that manifest and built Mathlib, including its dependency objects. From the repository root, give a new output directory outside the checkout.

```sh
pkg=n1/research/overlap_adjoint_20261205/ExactContacts
python3 -I -B -W error -u "$pkg/verify.py" --env "$ENV419" --out "$OUT" --jobs 2
```

With no `--env`, the environment is `n1/research/mass_gap_formal_20261227`. The environment supplies Lean and Mathlib. Project modules are compiled into `$OUT`. Use `--sources-only` to check the source closure without a Lean build. One may first run `--upstream-only`, then rerun without that flag with `--resume` on the same private output. Resume validates content hashes, commands and recursive import fingerprints and assumes the builder controls those records. For a separate review start with a fresh output directory.

## Sources

[sources.tsv](sources.tsv) gives each import name, repository path, original SHA-256 and, where different, the SHA-256 after applying [compat.json](compat.json). The latter gives zero-based half-open ranges and the complete replacement lines. These edits are local to the replay. They disambiguate identifiers under the combined imports and redirect two flat module names (`SpinRead`, `Plateau`) used by the magnetic reference. The pinned `D4Bridge.NativeProjection` drops the later `import XuGap` line to reproduce the statement donor's file. The one `XuGap` module comes from the pinned GoT closure. No donor file in the checkout is edited.

* Original finite law, native statements and selected stages come from the graph of [LatticeOpen](../../lattice_gap_open_20261230/README.md), extended by the source paths in the table. See [the U14 review](../../mass_gap_u14_kernel_cross_review_20261229/) and [the magnetic reference](../MagneticLimit/) for the analytic input, [the U04 Gram estimate](../../mass_gap_u04_actual_ward_gram_20261230/) for bordered determinants and [the conditional gap proof](../../gap_of_theory_20261227/README.md) for the root.
* The driver checks the two distinct GoT statement files in an isolated directory with no other project objects on its path. It checks object equality and the statement closure. It prints the three elaborated field lists, checks every theorem in [roots.txt](roots.txt) and inspects proof dependencies. The list is a selection for type and axiom reports. Replay includes **all** safe local constants and their transitive dependencies.
* The [kernel entry](kernel.lean.in) uses the hash-pinned loader and replay functions of [GoT](../../gap_of_theory_20261227/Replay.lean). It runs in a process importing Lean alone. The object files are read as data. The kernel starts empty, admits only the checked core literal base first, rejects unsafe, partial and native evaluation dependencies, and compares the replayed constants with the originals. Compiler-only helpers outside the proof graph are counted separately. This reuses Lean's kernel. It does not constitute independent scientific review.
* The root of [GoT](../../gap_of_theory_20261227/GoT/Stmt/Root.lean) is the universal implication from `GoT.SYM`. Neither its replay nor the two conditional applications establishes the missing physical realization. See [the exact fields](Requirements.lean).

## Author checks, 1 January 2027 UTC

The underlying 2,107-module GoT verifier ran from its pinned source set and accepted 71,184 constants. The combined driver built 5,889 project modules from scratch in a separate empty directory. Each later pass used `--resume` and checked the recursive records before reusing any object. The first full graph built another 330 modules, including all 310 local modules of commit `994148256080f10da0b6973956640cc4ee31f1f4`. The next pass checked 6,218 unchanged objects and compiled 90, including the changed root. The U05 extension verified 6,307 objects and compiled 572. The magnetic table pass verified 6,878 objects and compiled 32. The isolated GoT statement objects matched. All 138 named reports and three field lists passed. The empty kernel accepted all 113,746 constants across 6,910 project modules, including 3,659 safe declarations from 424 local modules and the conditional root. The only axioms in this closure were `propext`, `Classical.choice` and `Quot.sound`.

[verified.json](verified.json) records the combined output. [kernel.txt](kernel.txt) is the final kernel log. [statements.txt](statements.txt) records the shape and axiom reports with trailing spaces removed. The shape digest in the JSON refers to the raw log. The reports digest records this build, including local commands and object digests. The sources digest identifies the combined Lean source bytes independently of checkout paths. These are author checks. Independent review is pending.
