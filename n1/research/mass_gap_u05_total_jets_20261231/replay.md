# Reproducing the total derivative proof

Use a checkout with the Git objects below. Work in this directory.
The tested versions are Git, Python 3.12.14, elan, Lean 4.19.0
(`6caaee842e94`) and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Build the locked
libraries from the [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/mass_gap_formal_20261227)
including `Mathlib.olean`. [verify.py](verify.py) checks the lock,
compiler version and dependency Git revisions.

## Sources

[inputs.py](inputs.py) reads Git blobs. The upstream graph has
2,107 modules from the [GoT closure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227),
334 [supplementary modules](inputs.tsv) at [fa3cc575c22a579d39aab5ec513fa9926e0292f7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7)
and 22 modules from the [derivative criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Result.lean)
at `06da70a5abe5318a3e86b43abfe54c377e56151b`. The graph is checked for exact closure at each of
these stages. The 25 local modules import this fixed graph. A
single entry [Result.lean](Result.lean) reaches the entire build.

## Commands

A fresh build of the complete source closure can take hours.

```sh
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
python3 -I -B -Werror -u verify.py --sources-only
python3 -I -B -Werror check_profiles.py
stage=$(mktemp -d)
python3 -I -B -Werror -u verify.py --out "$stage/all" --jobs 2
python3 -I -B -Werror -u audit_build.py "$stage/all"
python3 -I -B -Werror -u test_audit.py "$stage/all"
```

To repeat with an independent build of the local modules and
the nonhistorical inputs, use new output paths.

```sh
python3 -I -B -Werror -u verify.py --build-inputs-only \
    --got-objects "$stage/all" --out "$stage/inputs" --jobs 1
python3 -I -B -Werror -u verify.py --input-objects "$stage/inputs" \
    --out "$stage/second" --jobs 2
python3 -I -B -Werror -u audit_build.py "$stage/all" --compare "$stage/second"
```

* `--got-objects DIR` reuses the 2,107 historical inputs.
  `--input-objects DIR` reuses all 2,463 upstream inputs.
  Both options check the exact source bytes. Use trusted builds
  for this shortcut. Equality of sources alone cannot authenticate
  an object.
* `--replay-only DIR` runs the kernel check on a retained output
  and writes the generated driver, roster and kernel log there.
* [audit_build.py](audit_build.py) checks the graph and sources,
  declaration inventory, both sets of axiom reports, driver, logs
  and object inventory. This is a check of retained evidence.
  [test_audit.py](test_audit.py) makes isolated changes to a
  temporary copy. It unlinks the individual test target before
  writing it. The recorded object digests describe this particular
  toolchain and require investigation if different.

## Recorded runs

On 31 December 2026 UTC I compiled the 25 local modules twice,
with `--trust=0`, `-DwarningAsError=true` and one Lean thread
per process. I used two retained input builds of the
[preceding proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/replay.md), each with 2,463 verified
sources. They shared the historical GoT objects and toolchain.
At 07:41:51 UTC the comparison found identical bytes for all
2,488 project sources and objects, plus the joint object.

The [earlier build](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/replay.md) requested all 371 roots of the
derivative criterion separately. The closure requested here starts
from the local roots and the GoT roots. It touches just the part
of that earlier development needed by the new statements, so its
replayed constant count can be smaller.

The joint queries list every local declaration in sorted order,
independently of the order of the individual module reports.
The kernel driver re-elaborates `GoT.Defs` and `GoT.Stmt.Root` in
isolation and checks the GoT theorem and root. For this increment
it checks the exact five-way conjunction of [`Claim`](Result.lean#L76), the
component theorem types, the type of [`verified`](Result.lean#L78), and the module
of origin and kind of each local root. It replays the associated
dependency closure. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`.

| Observation | Result |
|---|---|
| Project modules and direct import edges | 2,488 and 4,510 |
| Local declarations | 372 theorems, 101 definitions, six structures, three abbreviations and one inductive predicate |
| Axiom reports | 474 using all three, one using `Quot.sound` and `propext`, three using `propext` alone, five with none |
| Kernel | 10,432 modules including libraries and 74,095 replayed constants at 07:42:53 UTC |
| Negative controls | 89 rejected audit mutations and one rejected compiled object mismatch |

These are SHA-256 digests.

| Item | Digest |
|---|---|
| Supplemental path list | `88ed3f1a18f41eef6128618de2b33a9afe761fed546601351e39f9c8de35dc52` |
| 2,441-module graph | `461a16d11d73dbfd66721a4224a1b1f0492b1ad88c456bce5b269d7ac491272b` |
| 2,463-module graph | `1a17812cfbdbebaf33eff604a02add84c2c94bd2001dada07079e0c7815546b3` |
| `manifest.json` | `52afe888725e0e1e74736745919a38eec998b46e4c90c90ecd8fd313934a2867` |
| `roots.txt` | `6a3825f0ead698ee767dea4e747c553b2d59ca0fc1ec3ec2aec87682dc9251e3` |
| `Replay.lean` | `aa74da4b73550062b1f378c86fd2451298ebce44296772821291390ae272da07` |
| `readings.json` | `cca62d92adb6f94ef1856df8731341ef0578070b810811f23f82bd8de5c6ccd6` |
| Project and joint objects | `1d4cd10cd43b0bac8953aa46d632b2d6b2ff3622345172e0f8b399fbba84fe5d` |
| Matching project sources and objects | `24ea209a5c994db065aeb53b53a28a29038b111da22428942bac8c9d166050c6` |
| [Examples](checks.md) | `4503a9e54c8729d8345af332987a075febe97643f6a2294cbd779b742f712d4d` |

The proposition verified here concerns differentiation, choices
of coefficients and their classical readings. The kernel checks
the formal implications with exactly the stated premises.
