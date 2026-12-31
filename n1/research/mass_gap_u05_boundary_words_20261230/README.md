# Ordered reflection from a one-site estimate and an interface estimate

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [XuGap H1, U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
30 December 2026 UTC. [Scope](task.md) · [Kernel replay](replay.md).

The [positive heat matrix](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/README.md) for the SU(2) adjoint
overlap regulator carries a large, field-dependent gauge weight.
**One can remove the entire interior of its finite range action
while keeping positivity.** The proof absorbs each interior factor
into the words on the same side of the reflection plane. Only an
insertion near the two interfaces remains in the comparison.
The strip shrinks in physical units. This construction retains the
original gauge coupling, all four antiperiodic directions, the
Majorana signs and the contact terms.

## Two estimates still needed

Fix a period on the trajectory. Write $a$ for the spacing, $n$
for the number of sites on an axis and $L=na$. The
[reduction](Reduction.lean) for **exact ordered centering** uses
the following estimates at every sufficiently large fixed period.

1. [One site](chiral.md). For some integer $b\ge0$, at
   $m=a^{b+2}$ the real mean of the bare, contact-ordered chiral
   bilinear at one site is at most $a^{-b}$ for all sufficiently
   fine cutoffs. This is equivalent to a test on the ratio of
   partition functions at two strictly positive masses. It gives
   enough control for [all fixed words](powers.md), including a
   shift of the reflection plane with error $O(a^\ell)$ for
   every fixed $\ell$.
2. [Two interfaces](boundary.md). For each strict family of words
   and direction in its quadratic form, control the **negative
   part** of a signed connected response summed over the interface
   sites, at logarithmic heat times. A lower bound of order
   $-C(k+1)n^3 a^{3+\epsilon}$ suffices at each retained harmonic
   $k\ge1$. The response is averaged along a specified path.
   No absolute upper bound on the response is required.

These are hypotheses. The finite bounds proved here do not
establish either of them for the interacting continuum limit.

| Lean entry | Result |
|---|---|
| [`StripControl`](Interface.lean) | [Split, area and shrinking support](interface.md) |
| [`FaceControl`](Interface.lean) | Positive comparison and Hermitian change at every heat time and depth once the strict family fits |
| [`relative_gap`](RelativeRows.lean) | [All degrees, with an auxiliary positive sea](relative.md) |
| [`VacuumTests`](LocalTests.lean) | Exact chiral identity and six equivalent conditions |
| [`ChiralTransfer`](Result.lean) | Shift estimate and conditional [ordered B4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L93-L98) |
| [`verified`](Result.lean) | Joint kernel target |

The last implication assumes the covariant renormalization, label
reflection and conventions of the massless notes. It applies to
[`exactNotes`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/ExactNotes.lean), which replaces the scalar by
the mean of the ordered field. Equality with a separately specified
subtraction needs its own proof. See the [finite checks](checks.md)
for tests of the normalization, signs and limiting hypotheses.
No unconditional reflection theorem, mass gap or score change is
claimed.
