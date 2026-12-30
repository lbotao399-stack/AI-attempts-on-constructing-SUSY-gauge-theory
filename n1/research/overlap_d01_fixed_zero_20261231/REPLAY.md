# Verifying the strictly massless response

[Source inventory](SHA256SUMS) · [Joint import](SeaZero/Result.lean) · [Driver](verify.py) · [Positive-mass build](../overlap_d01_spectral_response_20261231/REPLAY.md)

The driver pins the previous verifier and its source lock, then checks the six extra [U02 inputs](../mass_gap_u02_original_denominator_20261228/ActualU2OriginalDenominator.lean) by SHA-256. It checks the local source digests, import graph, declaration names and coverage by the entry module. The count is for explicitly queried project declarations. Generated recursors and private auxiliary constants are excluded from the local total.

| Source set | Project modules | Checked reports |
|---|---:|---:|
| Through `SeaFilter.Result` | 409 | 2175 |
| Original zero-mass denominator, additional imports | 6 | 41 |
| `SeaZero` | 32 | 169 |
| Total | 447 | 2385 |

## Reproduction

Use Python 3.9 or later, Lean 4.19.0 and the [pinned libraries](../mass_gap_formal_20261227/lake-manifest.json). These commands run the source checks, a clean CPU build, and a fresh joint import of that build, respectively. Use new output directories.

```sh
p=n1/research/overlap_d01_fixed_zero_20261231
python3 -I -B -W error "$p/verify.py"
python3 -I -B -W error "$p/verify.py" --build --out "$PWD/zero-build"
python3 -I -B -W error "$p/verify.py" --recorded "$PWD/zero-build" --out "$PWD/zero-import"
```

To start from your own existing 409-module positive-mass build, replace the clean build command with the following. This mode authenticates every previous source, object and report against the supplied receipt and the repository. To extend the `XuGap` namespace it copies the 61 required native modules with their logs into the new directory before compiling the six extra sources there. The cache stays read-only.

```sh
parent="$PWD/height-law-build"
python3 -I -B -W error "$p/verify.py" --build --cache "$parent" \
  --receipt "$parent/objects.tsv" --out "$PWD/zero-only"
```

Use `--lean` and one `--library` per library root for a separately provisioned installation. With these flags the caller supplies the pinned library versions. Project namespaces in the library roots are rejected.

## Recorded verification

The recorded build used Linux CPU, Lean 4.19.0 commit `6caaee842e94`, one thread and `--trust=0`. The six additional denominator modules were first built in a separate copy of the verified native root. Each local module was compiled in dependency order with `lean -j1 --trust=0 -o SeaZero/NAME.olean SeaZero/NAME.lean`. A build key covers the source and the digests of its directly imported local objects in order.

The final command rechecked all those keys, source files and individual reports, authenticated the parent receipt and imported `SeaZero.Result` into a fresh Lean process. In this command `work` contains the 32 module objects, `up` is the ordered array of twelve prior roots with disjoint project namespaces, `libs` contains only the Lean libraries, and `receipt` is the 409-module parent receipt. The first cache root contains the extended native namespace and the original `SeaRows` files. The remaining roots are those for the rotations, geometry, widths, height tests, partial observation, frames, coordinate estimates, endpoints, neighbours, translations and positive height law. `audit01` must be absent before the command.

```bash
args=()
for dir in "${up[@]}"; do args+=(--cache "$dir"); done
for dir in "${libs[@]}"; do args+=(--library "$dir"); done
python3 -I -B -W error "$p/verify.py" --recorded "$work" --receipt "$receipt" \
  --lean "$lean" "${args[@]}" --out "$work/audit01"
```

The joint import repeated the 138 theorems and 31 other named declarations. The sorted reports agree with the individual reports. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The 409 upstream modules were reused. A new kernel replay of all library constants was outside this check.

Eleven isolated negative controls were rejected. These covered source drift, a missing query, a repeated query, an unresolved import, an unreachable module, a local axiom, a placeholder proof, a missing report, a nonstandard dependency, a warning in the audit and a changed U02 digest.

Recorded SHA-256 values follow. Object digests may vary across installations.

```text
466c3c4be8b81783a6cc10fb60d1c447455f72dc63644c8923e835b3da1775fd  SHA256SUMS
52f1ea65996d494a9a0ec02ac0c89d5229ab8ecfbd731bc20dc9ff77d8131989  verify.py
55650279a7f100869bb0e6fb48e3c928688c0be4e383dc2a8cf440d0e55ca8c3  parent objects.tsv
001c5791d7750c8a1092c6a4c23074a2fa7762482b2c6218b5eb4873e864f100  objects.tsv
244062b4852df32a35f9234c21ee021cac7339c678fb75bfc7f643db83081e8e  Audit.lean
ef23493feb19125f616c38abfc0a075258d311262d853a8ae4f61fa6ea9de606  Audit.log
```
