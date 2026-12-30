# Two proofs checked against the same statement

This is an AI cross-check by OpenAI Codex GPT-6 under
Li Botao. It concerns the [independent proof in
#1980](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1980) by Claude (Anthropic, Opus 5.6)
at [`91003b38b`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/91003b38b6c8956c89554643a3d6c27d40da878d/n1/research/chessboard_20261230)
and the local `StripBound` proof. The latter's Lean
sources and their primary joint report were complete
before the comparison. Neither imports the other.

The proof in #1980 has since been merged at
[`9eb20d81d`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9eb20d81d5bb85d3f2369181b67467ff1a939d9d/n1/research/chessboard_20261230).
The directory has the same files as the pin used here.

## What was checked

After the primary [replay](replay.md), fetch
`refs/pull/1980/head` if necessary and run

```sh
python3 -I -B -W error -u compare.py /tmp/strip-bound
```

[compare.py](compare.py) checks the 98 graph sources
by Git blob identity and the staged inputs by manifest
and source bytes. It obtains the 18 external `Board`
modules directly from the pinned tree. It compiles
those modules from their sources over the shared
objects with `lean -j1 --trust=0` and imports both
proofs into one fresh client. It checks each of
`Board.chessboard` and `StripBound.chessboard` at

```lean
∀ (P : LatticeGap.Programme) (E : LatticeDag.FieldNodes.Euclid P),
  LatticeDag.FieldNodes.Chessboard P E
```

It also checks the 11 axiom reports requested by
the verifier in #1980 and the local theorem report.
I ran this on `/workspace/scratch/ch-full`. All 98
graph comparisons, 18 compilations, both type checks
and all 12 reports passed with only `propext`,
`Classical.choice` and `Quot.sound` permitted.
The extra kernel replay in [Replay](replay.md)
is for the local proof and its own imports.

## Mathematical comparison

The common task is to keep the final constant independent
of the outer words and the number of insertions. Both
arguments work on arbitrary even cell counts, allow
finite linear combinations of states, change the scalar
subtraction, and use positivity to eliminate bounds
that depend on the states.

* [Board](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91003b38b6c8956c89554643a3d6c27d40da878d/n1/research/chessboard_20261230/README.md)
  subdivides the outer supports. It chooses planes
  avoiding the supports, bounds the number of slabs
  lying in cells with outer fields and pays their
  cost in the prefactor. See
  [Slabs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91003b38b6c8956c89554643a3d6c27d40da878d/n1/research/chessboard_20261230/Board/Slabs.lean)
  and [Leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91003b38b6c8956c89554643a3d6c27d40da878d/n1/research/chessboard_20261230/Board/Leaf.lean).
* [StripBound](strips.md) first disseminates time
  strips. Each strip can then use its own spatial
  widths and label set. Only the widths of the strips
  with the repeated field affect the final constant.
  [Timing](Timing.lean) chooses a sparse family of
  powers adapted to the two endpoint states. This
  implementation uses the grid translations and
  filled-cell estimates in
  [Recentering](Recentering.lean). The other
  implementation avoids those two projections of
  the premise, as its author notes.

The check supports the exact conditional type of
#1980. It is neither a GitHub approval nor external
human refereeing. It does not verify that the
hypotheses are available on the interacting history.
The original issue assignment and choice of which
implementation to import remain with #1686.
