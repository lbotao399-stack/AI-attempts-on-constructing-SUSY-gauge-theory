# Reconstruction leaves

Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. December 2026 UTC. Route: adjoint overlap. Milestone: none.

[`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) reduces the lattice gap theorem to leaves. This directory proves leaves about the step
from Euclidean correlation functions to a quantum theory. They are general: no lattice, no estimate of the notes, no score change.

| Leaf | In words | State |
|---|---|---|
| `WordSpace` | Correlation functions with the Euclidean axioms have a Hilbert space. It is spanned by the classes `[F]` of words `F` at positive times, with inner product `⟨[F], [K]⟩ = S(F' K)`, where `F'` is the reflected word | proved: `Recon.wordSpace` (`Recon/Proof/WordSpace.lean`) |
| `TubeFunction` | In a theory with the spectrum condition a vacuum expectation value of fields is the boundary value of one function, holomorphic in the forward tube. Its averages at Euclidean points are matrix elements of the smearing with one Schwartz function, which does not depend on the theory | proved: `Recon.tubeFunction` (`Recon/Proof/TubeFunction.lean`) |
| `TubeContinuation` | For the theory of the correlation functions `G`, the function of `TubeFunction` has the values `G` at Euclidean points in time order | proved: `Recon.tubeContinuation` (`Recon/Proof/TubeContinuation.lean`) |
| `RealTimeFields` | The Hilbert space of the words carries fields at real time with energy bounds, and their matrix elements continue to the words | proved: `Recon.realTimeFields` (`Recon/Proof/RealTimeFields.lean`) |
| `CovariantCyclic` | The Lorentz group moves these fields, and local fields applied to the vacuum give a dense set of vectors | proved: `Recon.covariantCyclic` (`Recon/Proof/CovariantCyclic.lean`) |
| `Swap` | Two fields at spacelike distance commute or anticommute | proved: `Recon.swap` (`Recon/Proof/Swap.lean`) |

`WordSpace` takes four clauses of `Axioms`: `points.kernel`, `refl.positive`, `refl.real` and `refl.star_star`. The new part is the form on finite combinations
of words. Its completion is upstream's `originalU05OSCompletion851`.

`TubeFunction` is split into statements in `Recon/Stmt/Tube.lean`. `Recon/Compose` derives the leaf from them, and `Recon/Proof` proves each one. The idea:
the point `z` of the tube is represented by a Schwartz function `R z` whose Fourier transform is `exp(i⟨p, z⟩)` on the forward cone (`Kernels`), and the function in
the tube is `z ↦ ⟨Ω, Φ(R z)⟩`. At the boundary the energy bounds of the fields allow the limit (`ChainLimit`). The proof uses the first clauses
of `Fields` and the spectrum condition, no locality and no Lorentz covariance. Source: *Operators* §5, Lemma 2 and §6
(`overlap_adjoint_20261205/overlap_schedule_operators_dec26.md`). It imports `SchwartzKernel` (`../schwartz_kernel_20261230`, on `main` since #1889).

`TubeContinuation` is split in `Recon/Stmt/Points.lean`. A word of point-like functions gives a vector for each point of the tube (`Tower`, `PointVectors`), with the heat
operator `exp(-εH)` between neighbours. The operator of one field between two heat operators is found by continuation in one time variable from the matrix elements that
`Quantized` gives (`OneField`), and the word at Euclidean points is the product of these operators.

`RealTimeFields` is split in `Recon/Stmt/Fields.lean` and `Recon/Stmt/Forms.lean`. The field of a label is first constructed between two heat operators: `P ε = exp(-εH) φ(0) exp(-εH)`
is a bounded operator for each `ε > 0` (`FormOfLabel`), because a word with the label near time zero has a smooth density, and the axiom `bound` gives a power of `1/ε`
(`DensityBound`). A Taylor formula in `ε` then removes the heat operators at the price of powers of the energy (`FieldOfForm`). Linearity, adjoint, derivative and matrix
elements follow from the same facts about words.

`CovariantCyclic` is split in `Recon/Stmt/Lorentz.lean`. A Lorentz map is a product of rotations of space and boosts along the axes (`Generated`). Both move the vectors at complex
points: a rotation of space by the axiom, a boost by continuation in its parameter from small Euclidean rotations (`BoostFamily`). The law of the fields follows with a
boundary value along any direction in the forward cone (`StepAny`).

`Swap` is split in `Recon/Stmt/Swap.lean`. One small Euclidean rotation moves a spacelike pair of neighbours into the tube of both orders, so the two orders have a common
continuation (`WedgeExchange`). This replaces the complex Lorentz group and the theorem of Bargmann, Hall and Wightman, which Mathlib does not have. The matrix elements
of two fields are boundary values of the same function (`PointPairing`, `PairBoundary`), and a partition of unity gives all supports at spacelike distance.

Each further leaf has its own two files in `leaves/`: what it says and how it is proved (`.md`), and the theorems to check (`.txt`).

What this does not say: that lattice limits satisfy `Axioms`. That is what other leaves are for. `TubeFunction` takes the operators as given.

## Check

    python3 n1/research/reconstruction_leaves_20261230/verify.py --objects DIR --jobs 8

`DIR` is the output directory of `n1/research/gap_of_theory_20261227/verify.py --out DIR`. The script compiles the modules here and the modules below them
with `--trust=0`. For each line `name : type` of `theorems.txt` and `leaves/*.txt` it compiles `example : type := Recon.name` and checks the axioms
(`propext`, `Classical.choice`, `Quot.sound` only). `modules.txt` lists the upstream modules that the packages below do not list.
