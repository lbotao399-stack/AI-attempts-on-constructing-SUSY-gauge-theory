# Verifying the vacuum comparison

[Source inventory](SHA256SUMS) · [Joint import](SeaRatio/Result.lean) · [Driver](verify.py) · [Zero-mass build](../overlap_d01_fixed_zero_20261231/REPLAY.md)

The driver pins the previous verifier and its source lock, then checks eight additional [U02 inputs](../mass_gap_u02_finite_measure_20261228/PhysicalCongruence.lean) and eight [Ward Gram inputs](../mass_gap_u04_actual_ward_gram_20261230/WardGramPfaffian.lean) by SHA-256. It checks the local source digests, import graph, declaration names and coverage by the entry module. The count is for explicitly queried project declarations. Generated recursors and private auxiliary constants are excluded from the local total.

| Source set | Project modules | Checked reports |
|---|---:|---:|
| Through `SeaZero.Result` | 447 | 2385 |
| Additional Pfaffian imports | 16 | 84 |
| `SeaRatio` | 29 | 132 |
| Total | 492 | 2601 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_vacuum_comparison_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/comparison-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/comparison-build" --out "$PWD/comparison-import"
```

To start from your own existing 447-module zero-mass build, replace the clean build command with the following. This mode authenticates every previous source, object and report against the supplied receipt and the repository. To extend the `XuGap` namespace it copies the 67 required native modules with their logs into the new directory before compiling the sixteen extra sources there. The cache stays read-only.

```sh
parent="$PWD/zero-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/comparison-only"
```

Use `--lean` and one `--library` per library root for a separately provisioned installation. With these flags the caller supplies the pinned library versions. Project namespaces in the library roots are rejected.

## Recorded verification

The recorded build used Linux CPU, Lean 4.19.0 commit `6caaee842e94`, one thread and `--trust=0`. The eight additional U02 modules were reused after comparison with their recorded sources, objects and logs. The eight Ward Gram modules were built in an isolated copy of the verified native root. Each local module was compiled in dependency order with `lean -j1 --trust=0 -o SeaRatio/NAME.olean SeaRatio/NAME.lean`. A build key covers the source and the digests of its directly imported local objects in order.

The final command rechecked all those keys, source files and individual reports, authenticated the parent receipt and imported `SeaRatio.Result` into a fresh Lean process. In this command `work` contains the 29 module objects, `up` is the ordered array of thirteen prior roots with disjoint project namespaces, `libs` contains only the Lean libraries, and `receipt` is the 447-module parent receipt. The first cache root contains the extended native namespace and the original `SeaRows` files. The remaining roots are those for the rotations, geometry, widths, height tests, partial observation, frames, coordinate estimates, endpoints, neighbours, translations, positive height law and zero-mass response. `audit01` must be absent before the command.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

The joint import repeated the 117 theorems and 15 other named declarations. The sorted reports agree with the individual reports. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The 447 parent modules were reused. A new kernel replay of all library constants was outside this check.

Eleven isolated negative controls were rejected. These covered source drift, a missing query, a repeated query, an unresolved import, an unreachable module, a local axiom, a placeholder proof, a missing report, a nonstandard dependency, a warning in the audit and a changed U02 digest.

Recorded SHA-256 values follow. Object digests may vary across installations.

```text
940044ecd80a1de366d1c8d0ae9e86b1e0a5985a333ed7e5bc557bd6347254f8  SHA256SUMS
f970a4cd49342f37baedc1c6ea4bdab16e8fdba141490ed010a1da1d35157014  verify.py
001c5791d7750c8a1092c6a4c23074a2fa7762482b2c6218b5eb4873e864f100  parent objects.tsv
02db4ba41500553c0ca471c7325343954a660d76bf731b26c5e24a6f0a863d82  objects.tsv
ae6e19b481804a93db092b3b54574f693045eeecbcb089145343873bd259a7c1  Audit.lean
118bc321dff152719960ff04df8659230fcf229919eb80c9726570eba4f27b32  Audit.log
```
