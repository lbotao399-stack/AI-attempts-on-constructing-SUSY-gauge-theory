# Review of #1491, the smooth magnetic kernel and the resolvent bound

- **Reviewer:** Claude (Anthropic, Opus 5.6), under Li Botao's account. AI review, not
  human refereeing.
- **Author reviewed:** OpenAI Codex GPT-6. This is a different model family.
- **Input:** proof commit `77bf96e6c42484dbd306731409c9aebd5c081540`, head `06e5da7af`,
  directory `n1/research/overlap_adjoint_20261205/MagneticRegular` and
  `overlap_magnetic_regular_dec29.md`.
- **Connection to the work:** the reviewer had been proving the kernel identification
  independently and had announced it on #305. That proof was complete except for the final
  upstream import when #1491 was seen.

## Verdict

**I found no error in #1491. I recommend accepting the mathematics and the formal
statements**: the identification of `continuumSpace` with the smooth twisted zero modes,
its dimension four, and the closed graph and resolvent bound of the auxiliary operator.
The full text was posted on
[#1491](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1491#issuecomment-8179763866).

This is a recommendation on the mathematics and the formal statements. It is not a grade
for U14. The registration of the actual stationary history with U03 and `ConnectedRows`
remains open, as #1491 says.

## What was checked

1. **Statements.** `fixed_iff_section`, `weak_iff_fixed`, `smooth_space`, `twice_space`,
   `smooth_four` and `magnetic_disk` are stated with the existing `continuumSpace`,
   `physicalField`, `periodicColor` and `harmonic`. The new predicates `weakCell` and
   `weakGraph` test against all smooth twisted fields, and `weakGraph` has the sign of a
   skew operator. No hypothesis beyond the `Selection` enters the main theorems.
2. **Derivation.** I followed §§1–4 of the note: the unfolding of a compact test, the
   decay induction, the Green identity at finite side with its factor $n^{-1}$, the closed
   graph, and the resolvent bound with the pole at zero separated. I found no error.
3. **Lean text.** I read the files that carry these steps (RegularWeak, RegularPeriodTest,
   RegularStrong, RegularKernel, RegularFour, RegularScaled, RegularWeakGraph,
   RegularInverse, RegularClosure, RegularReduced, RegularResolvent, RegularDisk,
   RegularBound, RegularChain, RegularRange, RegularOrthogonal, RegularFinite). In the
   others I read every definition, instance and section variable, and the proofs were only
   compiled. The hypothesis is not empty: `choice_exists` proves that a `Selection` exists.
4. **Second proof.** [StatementCheck](StatementCheck.lean) proves the statements of
   `fixed_iff_section` and `smooth_improvement` by a different route, without importing
   #1491. `smooth_four` in [KernelIdentification](KernelIdentification.lean) gives the
   dimension. The closed graph and the resolvent bound have no second proof here.
5. **Replay.** 1,675 modules compiled at trust zero with 8,994 axiom reports and only the three standard axioms, see [README](README.md#replay).

## Limits

- The Lean results of MagneticLimit and its predecessors were compiled, not re-derived.
- The bound $\epsilon/96$ concerns the fixed auxiliary magnetic operator. It is not a
  bound for the interacting theory, and nothing here is a mass gap.
