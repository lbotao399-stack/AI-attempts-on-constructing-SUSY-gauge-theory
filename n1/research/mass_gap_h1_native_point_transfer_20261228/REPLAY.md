# Reproducing the native point-transfer proof

[Statement and residual hypotheses](README.md) · [Kernel driver](verify.py) · [Source closure](sources.json)

All 1,692 earlier Lean sources match [3f3877b75](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3f3877b758b0e6fb4d3ba88ab20580d445d37749). Another 53 inputs, including the common tagged A2 application and the scalar and unit labels, match [dc65fa8f2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dc65fa8f274f040cb0566e874df5f055e82c7bda). The five angular and scalar inputs match [67108e949](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/67108e949bd820ee70dc3dd8f90106a559732d00). The fifteen spectator and energy inputs match [dcd24b738](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dcd24b73865e8cf08d74828ac074b3e97cd0dda0). The 46 physical terminal inputs match [dec0da56c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dec0da56cb62d88d5c9b491839bf4f54d496937c). The 24 tagged sector inputs match [ec0b94581](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ec0b94581f6a0fa36dfe1d505fb81ec2f98b9b80). The 1,360 additional dependencies for the magnetic measurements also match [ec0b94581](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ec0b94581f6a0fa36dfe1d505fb81ec2f98b9b80). The new files use the module prefix `D4Bridge` and the namespace `XuGap.NativeSchwartz`.

## Source check

From the repository root, with Python 3.9 or later, run

```bash
d=n1/research/mass_gap_h1_native_point_transfer_20261228
python3 -I -B -W error "$d/verify.py" --sources-only
```

This checks the lock, source bytes, imports, reachability and explicit audit names without running Lean. The driver copies each source to the corresponding module path in a new directory. It rejects duplicate audited names and unexpected declarations among the public statements of this supplement.

### Replaying historical imports

Six `LocalBounds` files (`Hook`, `Projection`, `Null`, `Gradient`, `Displace` and `Timelike`) originally imported a smaller `XuGap` umbrella. In the temporary directory only, the driver replaces that import with the thirteen original imports from [0dbd0f4fe](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0dbd0f4fea2ca8d642bbb20ab43e0678c9dd2626/n1/research/mass_gap_formal_20261227/XuGap.lean). The historical list has SHA-256 `12ca6ba738491d4fd6e5a584d3e054d8b214c6200278dff2b7e4d20efb54f5c0`. [NativeProjection](NativeProjection.lean) imports the current umbrella directly. This keeps the newer dependencies available at the interface while preserving the original local proof environments.

For `LocalBounds.Small`, the driver preserves the 72 guarded axiom reports and repeats their print commands outside the guards so the independent log reader can see them. The driver checks the input and staged hashes for every transformation. All seven files keep their original proof bodies. All other sources are compiled byte for byte.

## Kernel replay

Use Lean 4.19.0 (commit `6caaee842e94`) and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` with the [pinned dependencies](../mass_gap_formal_20261227/lake-manifest.json). No previous project objects are needed. In a prepared checkout with Lake dependencies built in the formal project, run

```bash
python3 -I -B -W error "$d/verify.py" --jobs 2
```

The recorded isolated replay used Bash, Python 3.10.12 and the following explicit package paths. Set `lean` to the absolute executable path and `math` to the matching built Mathlib checkout. The explicit mode checks the project manifest and compiler version. It relies on the operator to provision matching trusted external package libraries. Our environment checked its recorded package-object hashes before starting the driver.

```bash
set -euo pipefail
d=n1/research/mass_gap_h1_native_point_transfer_20261228
scratch=$(mktemp -d)
args=(--library "$math/.lake/build/lib/lean")
for p in "$math"/.lake/packages/*/.lake/build/lib/lean
do
  if test -d "$p"
  then
    args+=(--library "$p")
  fi
done
python3 -I -B -W error -u "$d/verify.py" --lean "$lean" \
  "${args[@]}" --out "$scratch/proofs" --jobs 20
sha256sum "$d/sources.json" "$scratch/proofs/reports/PublicCheck.log" \
  "$scratch/proofs/reports/HelperCheck.log"
```

Every source is rebuilt with `-j1 --trust=0`. The verifier accepts only explicit axiom reports, allowing `propext`, `Classical.choice` and `Quot.sound`. It then checks the 2289 new public names again in one file importing only `D4Bridge.TailThreshold`.

| Layer | Modules | Distinct audited names |
| --- | ---: | ---: |
| Formal project and root inputs | 1354 | 5,208 |
| Earlier native supplements | 338 | 1,024 |
| Published A2 and scalar inputs | 53 | 178 |
| Published angular and scalar inputs | 5 | 10 |
| Published spectator and energy inputs | 15 | 38 |
| Published physical terminal inputs | 46 | 117 |
| Published tagged sector inputs | 24 | 84 |
| Published magnetic inputs | 1,360 | 7,362 |
| This supplement | 713 | 2289 |
| Total | 3,908 | 16,310 |

The new names comprise 1741 theorems and 548 definitions. The table counts each per-module audit once. The single-import check repeats the new names. A separate `HelperCheck.lean` imports the same entry and checks six upstream lemmas outside the table. These six names are disjoint from the per-module list. The clean run reported zero diagnostics. These SHA-256 values identify the inputs and both single-import reports.

```text
a1edf77fb7256aa8f386311cdea13a441f36e000a90a7fd4b78970ffbc9b365e  sources.json
337b8a7d187913eae17bc1268b7021c02080f2ce30fa1a61079cdae587932f95  proofs/reports/PublicCheck.log
d097fe56df4c3e0ad473d945104cd2cd2de865f48d1e2a93cd2f3bcdfc1d5e26  proofs/reports/HelperCheck.log
```

A second local check compared the returned logs and the staged bytes with every locked source and checked the same 2289 reports against the per-module records. Mathematical review of the interface to the physical theory is separate.
