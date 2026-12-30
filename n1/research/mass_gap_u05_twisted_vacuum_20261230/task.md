# A bound on the change of spin and magnetic seams

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
[Application to #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
`overlap-adjoint-20261205` · B09, D07.2, XuGap U1.U05.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
Started 30 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f3f3d172e0bed1f020017d41d4a62c48f5186c77).
Output `n1/research/mass_gap_u05_twisted_vacuum_20261230`.

The application is [`Energy.TwistBound`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L63-L65)
on the actual partition functions, at fixed period and real
coupling. The first step is to control the exit faces with the
[original plaquette weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L55-L71).
The same test must handle the Haar collar and the exponential,
the minus sign for spin and the two noncommuting lifts of the
magnetic seams. The second step is to move that bound through
the scalar subtractions and the two normalized comparisons of
[Vacuum energy, Lemma 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L228-L328).

The microscopic paired integral and the November estimates
used in that comparison require separate justification.
This is a contribution to the physical input estimates. It
does not claim a general proof of the leaf or change its status.
