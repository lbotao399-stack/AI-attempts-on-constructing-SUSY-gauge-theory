# Statements that older notes cite from the November 2026 manuscripts

The article takes no theorem from the manuscripts on massive QCD and on the chiral SU(5) theory (November 2026). It
cites them as literature. Many notes in `n1/research/overlap_adjoint_20261205/` were written with these manuscripts at
hand and quote their numbers. This page says where each quoted statement is proved in this repository. If you read a
number in a note, use the proof listed here. Do not add new citations of this kind.

## The gauge field: §§1–16

| Quoted | Subject | Proof here |
|---|---|---|
| Definition 3.1, §§1–3 | block average of the links, partition of unity | article, Section 3; [predictor](gauge/predictor.md), Part (a) |
| §§7.1–7.4, (7.4) | ranges, colour projection, form of the density, norms | article, Section 5; [expansion](gauge/expansion.md), §0 and (6.1); [filled states](matter/filled-states.md), §6 |
| Theorem 8.1, Lemma 8.2, (8.15)–(8.19), §8.7 | linearized flow of the links, interpolation, curvature rows | [linear flow](gauge/linear-flow.md), Theorems 1 and 2, §8 |
| Theorem 9.1, Lemma 9.3 | gap of the fluctuations, determinant, sum of the increments | [fluctuation](gauge/fluctuation.md), Theorem 1; [loop](gauge/loop.md), Theorems 1–3 |
| Lemma 10.3, Corollary 10.4 | energy of rough regions | [rough fields](gauge/rough.md), Theorem 5 |
| §10.2, Lemmas 10.5–10.8, (10.20)–(10.30) | covariance with finite range, centre, admissible charts | [expansion](gauge/expansion.md), Propositions 4.2, 4.4, 4.5 |
| Lemma 11.1, (11.2)–(11.9) | exact families with flags | [expansion](gauge/expansion.md), Theorems 6.2–6.4 |
| §12, (12.4)–(12.14) | tree bound, bounds of the clusters | [expansion](gauge/expansion.md), Lemmas 1.1–1.7, Theorem 7.4, Corollaries 7.5 and 7.6 |
| Lemma 13.1, (13.1)–(13.13) | response of the fine field, terms without gluinos | [predictor](gauge/predictor.md), Theorem B; [expansion](gauge/expansion.md), §8 |
| §§14–15, (14.1)–(15.10) | first two orders, normalization of the coupling | [loop](gauge/loop.md), Theorem 4; article, Section 6 |
| Lemma 16.1, (16.1)–(16.5) | first density | [expansion](gauge/expansion.md), Theorem 9.1 |

## The gluino: §§116–121

[Filled states](matter/filled-states.md), §12, has one line for each note.

## Scales, trajectory, limits: §§48, 122–127

[Limits](matter/limits.md), §10, has one line for each note.

## What is still assumed

The proofs above are complete relative to the following statements. Each is stated precisely at the place given. Whoever
proves one of them changes the entry in the same pull request.

| Statement | Where it is stated | Status |
|---|---|---|
| Classical action below the first level: covariant quadratic form plus local terms of third and higher order, with bounds uniform in the number of steps | [rough fields](gauge/rough.md), (J′); [loop](gauge/loop.md), (J) and (C′); [expansion](gauge/expansion.md), (A); [filled states](matter/filled-states.md), (G2) | trivial at the first level; for lower levels no proof is in the repository |
| Gluino kernels in a field with small plaquettes, in the form used by the cluster expansion | [expansion](gauge/expansion.md), (G) | kernel bounds in [filled states](matter/filled-states.md), Theorem 5.7, and in the notes cited at (G); the two formulations have not been compared line by line |
| Free gluino filter: analyticity and constants uniform in the level | [filled states](matter/filled-states.md), (F1)–(F3) | quoted from the note `overlap_schedule_bands_dec26.md` |
| A history with constant index and the growing one, started from the same bare coupling, stay together | notes `overlap_schedule_common_dec26.md` and `overlap_schedule_ratio_dec26.md` | proved in these notes, not rewritten in `proofs/`. Needed only for results on fields of dimension at most 9/2 that a note proves at constant index and `overlap_schedule_older_fields_dec26.md` carries over. The lower bound of the partition function does not need it: [limits](matter/limits.md), Section 3, proves it directly on the growing schedule |

None of these is taken from the November 2026 manuscripts.

No proof in `proofs/` has yet been reviewed by a person or by an AI system of another model family. The authors are Claude
agents; a second Claude agent that reads a proof is not an independent review.

## Lean

The steps with a finished Lean proof are listed in [`paper/STATUS.md`](../paper/STATUS.md). The Lean proof uses its own lattice weight
and block map. It is not a formalization of the text in `proofs/`, and it does not prove the statements assumed above.
`formal/overlay/Paper/FilledPfaffian.lean` proves that the scalar product of two filled states used in the Lean proof is the
ratio of Pfaffians in the definition of the theory.
