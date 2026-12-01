# Independent review: compact character measure

Task #112, `october-pure-reproduction`. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, root. Author reviewed:
ChatGPT, GPT-6 Astra Pro, `pure_ym_replay`.
Date: 25 November 2026. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

**Decision:** accepted for the construction of the character measure from
the stated ground algebra, its normalization, full support, and conditional
whole-word average. The physical chamber, algebra commutativity,
separability, and phase-selection inputs retain their stated boundaries.
This is a distinct-agent source and mathematical review, not a Lean run
or an independent reconstruction of every upstream operator.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `understanding/compact_character_measure_derivation.md` | `e40f2b97855785aa02540e3a93c5bc5c31db977ac04b746d89aebf053c95d393` |
| `understanding/compact_character_measure_source_registry.json` | `6c7a5c6963d14edcf82f0ad35466cdadd3cc157e81326e55b0d11dbefca9186d` |
| `review/compact_character_measure_registry_independent_result.json` | `297adc92b9b476ae7897c2c17bba2f6856f7c0a8685198ee4117551b61f31784` |

The original source is
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
as retained in committee
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
Imported standard theorems were checked in Mathlib revision
`81a5d257c8e410db227a6665ed08f64fea08e997`.

## Independent source and mathematical checks

1. I read all of `Ground/Spectrum.lean`, all of
   `Compact/State.lean`, the `read/name/frame/weight/J/reads`
   definitions and proofs in `Compact/Borel.lean`, and the objects,
   `Resolution.Out`, `receives`, `place_exists`, and `barycenter`
   in `Phase/Mixture.lean`. I also checked `OS.nil_norm` and the
   actual phase assembly calls listed below. All matrix/operator
   arguments are entire elements of the specified source algebra.
   [Spectrum][spectrum] · [Vector functional][state] · [Norm identity][borel]
   · [Objects and whole words][mixture]

2. `Ground.view` evaluates the Gelfand transform of the complete
   algebra. `Ground.bij` really is bijectivity onto all unital
   complex star-algebra homomorphisms to the complex numbers. The
   two continuity statements have distinct arguments and both are
   used. For `Ground.tiny`, equality on the supplied dense sequence
   extends by continuity to the whole algebra; the resulting
   continuous injection into the countable product is a closed
   embedding because its source is compact and target Hausdorff.
   Choosing the compatible metric preserves the existing topology.

3. The complex inner product is linear in its second entry. I checked
   the adjoint orientations in `Rep.real` and `Rep.squares`.
   For a nonnegative real continuous function, its continuous square
   root supplies the exact star-square identity. Thus `Rep.Lambda`
   is positive. `Rep.sees` is the actual Riesz measure of that
   functional. `Rep.pairings` extends its real integral identity
   to complex functions by their real and imaginary parts, with
   integrability justified on the compact space. No additional
   measure normalization is introduced.

4. The specialization in `receives_` is the inclusion of the source
   ground algebra composed with the inverse Gelfand equivalence.
   Forward and inverse Gelfand maps cancel on each full algebra
   element. `Rep.size` gives total mass equal to the squared
   vacuum norm; `nil_norm` gives that norm exactly one. All seven
   fields of `Resolution.Out` are filled by the arguments recorded
   in the note. The pinned Gelfand and Riesz theorems are imported
   standard results; this review checks their applicable statements
   and local use, not their entire Mathlib dependency closure.
   [Gelfand equivalence][gelfand] · [Riesz representation][riesz]

5. `Ground.attains` uses commutativity to move any operator
   annihilating the vacuum through every algebra element. It then
   uses the supplied dense vacuum orbit and continuity to conclude
   that the operator vanishes everywhere. The statement requires
   the actual `Steady` input through `Ground.full`; neither the
   dense orbit nor commutativity is inferred from normalization.
   I inspected `Ground.full` and the supplying statements without
   promoting their physical construction to this unit's conclusion.

6. The full-support argument applies to an arbitrary nonempty open
   set. The real nonnegative tent is continuous, vanishes outside
   that set, and takes the strictly positive value `r` at its
   center. A zero-measure open set makes its `L²` class zero.
   `Rep.reads`, or equivalently `Rep.weight` and the star-square
   integral, then makes its represented vector zero. The separating
   property forces the whole function to vanish, contradicting its
   center value. This proves the exact `IsOpenPosMeasure` contract.

7. The barycenter calculation fixes one translated slab for the
   complete distinct word before integrating over characters.
   `Out.ground` and `Spread.insertValue` give its value in the
   original table. The final translation uses the separate
   `S.Homogeneous` hypothesis. I checked `Work.B07.state`,
   `state_value`, `state_read`, `state_expect`, `state_receives`,
   and `answer`; a character acts on the whole multilinear word.
   The independent table and slab estimates consumed by these
   statements remain explicit inputs.

8. `Bid.Looms` is parameterized by proof arguments, so its body
   alone does not identify their active implementations. The note
   correctly traces `Work.B07.answer` and `Work.B12.answer`
   through both `Next.Phase.vacuum` and the actual
   `Next.BOUNDARY.at_order` constructor using `H.tables` and
   `H.basis`. I read `Loom.cleanse` to check the common resolution
   and subsequent selection. The common countable family,
   almost-everywhere vacuum-uniqueness argument, and retained null
   spaces are later work, not consequences of full support alone.

## Clarifications applied before acceptance

- Section 1 now explicitly retains the construction of `P.atom` from
  the chamber as an input and locates all subsequent algebra arguments
  on the full source space `V.D`.
- Section 9 now states `S.Homogeneous` before the barycenter calculation.

Neither change alters the source registry or the displayed calculations.
Future changes to the accepted note require a fresh hash-bound review.

## Mechanical evidence and limits

The independent lexical run passes **14 original files, 78 exact
declaration locations, 14 archive matches and 54 referential edges**,
including negative lexical controls. It performs no Lean elaboration,
namespace resolution, semantic edge verification or Git authentication.
Its `lean_run` and `proof_verified` fields are `false`.

The reviewed measure is attached to the actual supplied ground algebra
of the selected limiting table. This unit does not establish a direct
integral of the entire field theory, periodic-lattice realization of every
character, uniqueness of the infrared limit, or a mass gap. The official
formal replay has its own separate running receipt.

[spectrum]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Spectrum.lean
[state]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Compact/State.lean
[borel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Compact/Borel.lean
[mixture]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean
[gelfand]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/CStarAlgebra/GelfandDuality.lean
[riesz]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean
