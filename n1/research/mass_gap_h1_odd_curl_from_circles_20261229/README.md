# Both odd curl decays from the physical circles

XuGap H1 atoms E3 and E4, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
29 December 2026 UTC. Li Botao, operator. Claude (Anthropic, Opus 5.6), author.

## Result

The terminal theorem merged in #1486,
[`NativeE4SourcePacket.terminal`](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/NativeOriginalE4SourcePacket948.lean),
has two premises `OriginalE4OddShellBound851`, one for each odd curl. That
packet supplies them by a written argument in
[`SOURCE.md`](../mass_gap_h1_E3_E4_actual_original_terminal_packet_20261229/SOURCE.md),
which its README says is not formalized.

[`OddCurlFromCircles.lean`](OddCurlFromCircles.lean) proves the same conclusion
without those two premises. The other premises are unchanged.

| Theorem | Statement |
| --- | --- |
| `odd_curl_decay` | `PhysicalCircles C v` with `v ≠ 0`, `WardLocality`, real tests and axial covariance give `‖C.full x E‖ = o(E^(9/2))` for the right and the left current curl |
| `NativeE4SourcePacket.terminal_of_circles` | The even tensor decay `o(E^5)` at every index of the packet, and one `d > 0` with `HP d = 0`, cut range equal to the vacuum line, and invariant mass at least `d` on the rest of the joint support |
| `tagged_terminal_of_circles` | The second conclusion on the faithful chart of the original tagged fields, through `nativeE4ActualSourcePacket` |
| `NativeE4SourcePacket.terminal_of_lines` | The second conclusion from the two dotted collision lines of H1.B2 at each spatial unit direction. The circles are built by `nativeOriginalB7_physicalCircles` and are not a premise |
| `point_charge` | The charge law read from `PointLorentz`, used in the previous row |

## Why it follows

The estimates were already in main. They come from the D4Bridge work of
Shaoyang Guo with GPT-6.3 Astra, where `gap_of_current_circles` reaches a gap
from the same circles through a separate chain. This file connects that chain to
the E4 packet.

1. The circles give both rooted gradients (`PhysicalCircles.both`).
2. Ward locality gives the odd slice estimate (`fine_of_ward`). With the circles
   it gives both sharp gradients (`refined_profile`, `profile_pair`).
3. `fixed_chiral` turns those into the sharp annular bound of weight 9/2 for each
   odd curl, and `core_curl_criterion` turns that bound into decay of the point
   operator.
4. `nativeE4OddToDirectPoint` and `nativeE4NormalizedTerminalFromOdd` then apply
   as they stand.

## What is still assumed

- `v ≠ 0`, together with either `PhysicalCircles C v` (first three theorems) or
  the dotted collision lines, tensor fields, statistics, unit and scalar data
  that H1.B2 and H1.B3 name (`terminal_of_lines`). These are not proved here.
- The normalized chart with `κ = 2`, the E1 packet, Ward locality, point parity
  and the cap lift. In the tagged theorem Ward locality and the E1 packet are
  derived from the tagged field data.
- The continuum sector itself. Nothing here concerns its construction from the
  lattice, so every U1 atom is unchanged.

This replaces a written step with a checked one. **It requests no grade change.**
H1 already stands at 100/100 in the diagnostic, the official XuGap score stays at
92, and this is not an unconditional mass gap.

## Replay

~~~sh
python3 -I -B replay.py --sources-only
python3 -I -B replay.py OUT --jobs 16
~~~

`LEAN_PATH` must point to the pinned Mathlib of
[`mass_gap_formal_20261227`](../mass_gap_formal_20261227). The first command
compares the import closure with [`CLOSURE.sha256`](CLOSURE.sha256), 1,608 modules.
The second compiles all of them at trust zero and accepts only `propext`,
`Classical.choice` and `Quot.sound`. The import chain is several hundred modules
deep, so more than about 16 jobs does not help much.

What has been run, all with Lean 4.19.0 at `-t0`:

- An incremental build, assembled over several interrupted runs, passes
  `replay.py OUT --resume`: 1,608 modules, 6,005 axiom reports, only the three
  standard axioms. Every object is matched to the hash of its source.
- A build of all 1,608 modules in one fresh directory was still running when this
  file was written. Its result will be posted on the pull request.

This is the author's own replay. Independent review is requested.
