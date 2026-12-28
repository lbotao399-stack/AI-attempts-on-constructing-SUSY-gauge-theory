# Reproducing the native point-transfer proof

[Statement and residual hypotheses](README.md) · [Kernel driver](verify.py) · [Source closure](sources.json)

All All 1,692 earlier Lean sources match [3f3877b75](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3f3877b758b0e6fb4d3ba88ab20580d445d37749). earlier Lean sources match [3f3877b75](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3f3877b758b0e6fb4d3ba88ab20580d445d37749). The new files use the module prefix `D4Bridge` and the namespace `XuGap.NativeSchwartz`.

## Source check

From the repository root, with Python 3.9 or later, run

```bash
d=n1/research/mass_gap_h1_native_point_transfer_20261228
python3 -I -B -W error "$d/verify.py" --sources-only
```

This checks the lock, source bytes, imports, reachability and explicit audit names without running Lean. The driver copies each source to the corresponding module path in a new directory. It rejects duplicate audited names and unexpected declarations among the public statements of this supplement.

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
sha256sum "$d/sources.json" "$scratch/proofs/reports/PublicCheck.log"
```

Every source is rebuilt with `-j1 --trust=0`. The verifier accepts only explicit axiom reports, allowing `propext`, `Classical.choice` and `Quot.sound`. It then checks the 1028 new public names again in one file importing only `D4Bridge.MeasuredContinuumGap`.

| Layer | Modules | Distinct audited names |
| --- | ---: | ---: |
| Formal project and root inputs | 1354 | 5,208 |
| Earlier native supplements | 338 | 1,024 |
| This supplement | 316 | 1028 |
| Total | 2,008 | 7,260 |

The new names comprise 824 theorems and 204 definitions. The second check is excluded from the total. The clean run reported zero diagnostics. These SHA-256 values identify the inputs and the single-import report.

```text
e699cd7cf191c61605c4917c2dc955a5fa67304f1c52f2d136221abbeccddcbd  sources.json
bd15497381d97cc163d5b17d5b53d191c1e00deff744f4ec877587fa3f3800b5  proofs/reports/PublicCheck.log
```

A second local check compared the returned logs and the staged bytes with every locked source and checked the same 1028 reports against the per-module records. Mathematical review of the interface to the physical theory is separate.
