# Independent SU(2) fields and a finite-family test for the Ward variation

**New result.** Every classical label in the original SU(2) field
space has a unique finite expansion in sorted total derivatives of
independent fields. Its dimension bound can be read directly from
that expansion. With derivative-compatible coefficients this gives
an exact criterion for one supersymmetry variation to act on all
ordered correlation functions and selections.

Consider one current and one independent field of twice engineering
dimension $n+2$. The allowed responses are in $E_{n+3}$, a complex
vector space of dimension $b$. Each measurement compares current
flux with one possible field insertion and two readings with no
spectators. Check **every family of at most $b+1$ measurements**.
Within a family the field must be common to every measurement.
The scalar in the identity is determined by the empty readings.
Spectator labels need only be independent fields, in the prescribed
order.

If these tests pass at every origin then there is one variation
on the whole label space. It can be chosen to commute with all
four translations. Conversely any variation meeting the original
requirements passes all these tests. The tests still have
asymptotic content. They allow arbitrary shell profiles, selections
and finite word lengths. A finite set of simulations does not
discharge them.

## Proof guide

| Question | Argument | Lean result |
|---|---|---|
| What is the precise physical requirement? | [Original flux, order and limits](task.md) | [`acts`](Tests.lean#L91) |
| Are the proposed field coordinates really independent? | [Coefficient separation and filtered spanning](basis.md) | [`basis_law`](Result.lean#L52) |
| Can a variation be specified on the origins alone? | [Signed derivatives, extension and spectators](variation.md) | [`extension_law`](Result.lean#L60) and [`core_iff`](Shells.lean#L71) |
| How many probes must be solved together? | [Common response on all selections](panels.md) | [`flux_law`](Result.lean#L70) |
| Does changing the solution change a theory? | [Separated and reconstructed readings](identity.md) | [`Realized.theories_iff`](Theories.lean#L97) |
| How do the two actions enter the original theorem? | [Complete list and simultaneous reconstruction](lattice.md) | [`lattice_law`](Result.lean#L80) and [`consequences`](Result.lean#L95) |

The [last module](Result.lean) collects the exact propositions
[`BasisLaw`](Result.lean#L46), [`ExtensionLaw`](Result.lean#L55), [`FluxLaw`](Result.lean#L62), [`LatticeLaw`](Result.lean#L73) and
[`Consequences`](Result.lean#L82) into [`Claim`](Result.lean#L98), proved by [`verified`](Result.lean#L101).
The basis is a classical algebraic choice. It makes no assertion
that independent classical fields are distinguishable in the
interacting limit. The null dimensions of that limit are tested
separately.

## Reproducibility and scope

[Verification instructions and digests](replay.md) cover 12 new
Lean modules and 161 declarations. The [finite checks](checks.md)
exercise signed slots, repeated directions and simultaneous
equations with rational data. The physical implication requires
one common trajectory and the other original lattice and
reconstruction hypotheses. Neither numerical satisfaction of all
the current tests, the physical rank bounds, nor an unconditional
mass-gap theorem is claimed. This work makes no score change.

Research for [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
adjoint overlap, XuGap H1, U1, U05. Human operator Li Botao.
AI author OpenAI Codex GPT-6 `/root`. 31 December 2026 UTC.
The immediate input is [63eaab22c191b954bb02cd77bf0eb43920104d00](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/Result.lean)
in [#2387](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2387). Separate scientific review is pending.
