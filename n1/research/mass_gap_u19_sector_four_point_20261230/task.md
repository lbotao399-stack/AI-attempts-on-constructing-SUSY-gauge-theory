# Two short-distance tests in the sectors of the actual mixture

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
[Open question in #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8201540792) ·
`overlap-adjoint-20261205` · D05, U1.U05 and U1.U19.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
Started 30 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d1253f15e1c9806f4c9092b5649d124b4c277787).
Scope `n1/research/mass_gap_u19_sector_four_point_20261230`.

The initial target for this task is
[`Programme.CumulantSectors`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean).
The first missing step in [the node list](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/NODES.md)
is a proof of a nonzero connected four-point function in
almost every component. The nonzero cumulant of the mixture
[Running witness, (31)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md)
cannot by itself give this conclusion. Even a mixture of
centred Gaussian laws can have nonzero fourth cumulant.

Use the product and reflected product idea from
[Clustered sectors, (11)–(12)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_clustered_sectors_dec25.md)
and [Schedule sectors, (14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md).
The task is to use the actual sector decomposition of the
given mixture, with the common physical labels, including
the words of up to eight fields that control the second
moments. No identification of the older and newer sector
measures is assumed. Keep distinct the paper inputs, the
formal implications, and existence of a lattice limit.
The question is narrower than the full mass-gap theorem.

The [second test](running/proof.md) completes the reduction
of both parts of `Programme.NonfreeSectors` under the listed
continuum and mixture inputs. It addresses all four pairs
of points in `LogRunning`, with a single choice of the six
fields. The link to strict positivity is a
[separate integration check](running/positive.md).
This work does not change a score, its rubric or the
status of any construction node.
