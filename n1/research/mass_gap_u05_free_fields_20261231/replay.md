# Replaying the field basis and flux criterion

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
plus 22 modules from the [derivative criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Result.lean)
at `06da70a5abe5318a3e86b43abfe54c377e56151b` and 25 from the [total derivative construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Result.lean)
at `02c0d9340bb75b56cd318cea21ff90b0130956fb` and 16 from the [smooth quotient](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/Result.lean)
at `63eaab22c191b954bb02cd77bf0eb43920104d00`. The graph is checked for exact closure at each of
these stages. The 12 local modules import this fixed graph. A
single entry [Result.lean](Result.lean) reaches the entire build.

If the three input commits are absent from a local clone after a
squash, the original [PR head](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2387) contains all three.
Fetch it with `git fetch origin refs/pull/2387/head`. Keep the
immutable commit checks in place.

## Commands

A fresh build of the complete source closure can take hours.

```sh
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
python3 -I -B -Werror -u verify.py --sources-only
python3 -I -B -Werror check_panels.py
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
  `--input-objects DIR` reuses all 2,504 upstream inputs.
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

On 31 December 2026 UTC I compiled the 12 local modules twice,
with `--trust=0`, `-DwarningAsError=true` and one Lean thread
per process. I used two retained input builds of the
[preceding proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/replay.md), each with 2,504 verified
sources. They shared the historical GoT objects and toolchain.
At 09:16:21 UTC the comparison found identical bytes for all
2,516 project sources and objects, plus the joint object.

The [derivative criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/replay.md) and the
[total derivative construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/replay.md) as well as the
[relation theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/replay.md) have their own
root lists. The replay here starts from the GoT roots and all
local declarations. Its dependency closure only includes earlier
declarations that the roots actually use.

The joint queries list every local declaration in sorted order,
independently of the order of the individual module reports.
The kernel driver re-elaborates `GoT.Defs` and `GoT.Stmt.Root` in
isolation and checks the GoT theorem and root. For this increment
it checks the exact five-way conjunction of [`Claim`](Result.lean#L98), the
component theorem types, the type of [`verified`](Result.lean#L101), and the module
of origin and kind of each local root. It replays the associated
dependency closure. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`.

| Observation | Result |
|---|---|
| Project modules and direct import edges | 2,516 and 4,543 |
| Local declarations | 110 theorems, 42 definitions, three structures and six abbreviations |
| Axiom reports | 160 using all three, one with none |
| Kernel | 10,460 modules including libraries, 78,788 constants per replay |
| Negative controls | Rejected 67 altered audit records or inputs and one changed compiled object |

These are SHA-256 digests.

| Item | Digest |
|---|---|
| Supplemental path list | `88ed3f1a18f41eef6128618de2b33a9afe761fed546601351e39f9c8de35dc52` |
| 2,441-module graph | `461a16d11d73dbfd66721a4224a1b1f0492b1ad88c456bce5b269d7ac491272b` |
| 2,463-module graph | `1a17812cfbdbebaf33eff604a02add84c2c94bd2001dada07079e0c7815546b3` |
| 2,488-module graph | `1f889792e3774e236ffba59b5c8c8839b8eb839c26d9b36e65c6c19e94e19745` |
| 2,504-module graph | `248923cbde0d4e0fa450c02e0a7e846326664de3979290df5ee63e76b8bac18c` |
| `manifest.json` | `752db3b936d15526c9b2c8a5e6ee7a0b6496e5b5e33420f51ac86f3d5dac3172` |
| `roots.txt` | `4a5788f4cfbb9b9ecdde8d4c8a310ca9fddfdffc7f290f3b43711f2e6d2865c6` |
| `Replay.lean` | `180d34f54684af800c116b030e5908848a2110ce9aef5dd47962052abe65bdb3` |
| `readings.json` | `b9395689c857d0cf6d2a18ef0501e12dd63e7929b4d34d0f546abfaeb0f2c834` |
| Project and joint objects | `e56731aaa1a2a5098d2dff8fa00b73b47a870a49673d83e51c1256bdeef46379` |
| Matching project sources and objects | `b7466dcd0284971d886030963b8ccfdf1163871de34411320a0742e4a4e4f819` |
| [Examples](checks.md) | `9e4b4eae0a21b116e64eb8514e6308a5bff75637267456260c60a9730f3974d9` |

The algebraic freeness and extension statements are unconditional.
[`FluxLaw`](Result.lean#L62) and [`LatticeLaw`](Result.lean#L73) are criteria under their displayed
hypotheses. The physical conclusions in [`Consequences`](Result.lean#L82) retain
the other lattice and reconstruction requirements.
