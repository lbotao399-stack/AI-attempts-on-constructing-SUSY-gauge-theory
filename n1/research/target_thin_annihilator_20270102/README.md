# Local gluino equations and simultaneous reductions

The finite problem is to decide which polynomials can be discarded in a separated measurement. Fix one gauge field in the support of the Wilson weight. Mark the spin and colour coordinates over a lattice ball. The corrected local gluino equations from [the preceding calculation](../target_thin_gluino_20270102/README.md) span **exactly** the polynomials invisible to every Grassmann insertion outside that ball. A linear projection computes the corresponding representative even when the Dirac matrix has zero modes.

A second issue arises when one reduces several factors independently. The result is an ordinary Berezin integral with certain entries of its quadratic form removed. This gives a quantitative error estimate for the original, singly normalized, ordered measurement. The bound uses the variation of centered words on the same ensemble.

[Proof and precise assumptions](PROOF.md) · [Joint import](CheckThinAnnihilator.lean) · [Reproduction](RECEIPT.md) · [Source hashes](upstream.tsv) · [Declarations](declarations.tsv) · [Axiom report](axioms.json)

## Statements to use

| Lean entry | Conclusion | Scope |
|---|---|---|
| [Criterion](TargetThinAnnihilator/Criterion.lean), `equation_iff` | Annihilator of all exterior tests at one field | All centered polynomial multipliers are allowed in the equations |
| [Ball](TargetThinAnnihilator/Ball.lean) and [Residue](TargetThinAnnihilator/Residue.lean) | Extract the top degree in the marked variables and conjugate back by the Gaussian | Full finite algebra, including the empty and full marked sets in the underlying calculation |
| [OnArray](TargetThinAnnihilator/OnArray.lean), `reduced_read` and `canonical_test` | Single-slot equality for `RawArray.value` and equivalence for `NullAt` along the selected cutoff limit | Separation, reach, and for the limit the stated bare realization, local span and shrinking physical radius |
| [AllPieces](TargetThinAnnihilator/AllPieces.lean) and [Incidence](TargetThinAnnihilator/Incidence.lean) | Exact ordered product law with all spectator restrictions and the deletion rule for each matrix entry | Arbitrary finite sets represented by lists, including overlaps |
| [JointPrice](TargetThinAnnihilator/JointPrice.lean) | An integrated error bound using falling factorials of the marked population | The required variation bounds are displayed by degree |
| [PreserveDecay](TargetThinAnnihilator/PreserveDecay.lean) and [LetterPrice](TargetThinAnnihilator/LetterPrice.lean) | Centered bounds imply bounds for raw monomials, retaining the nearest-neighbour gains in the distance version | The centered estimates are analytical inputs |
| [PhysicalTransfer](TargetThinAnnihilator/PhysicalTransfer.lean) and [Separated](TargetThinAnnihilator/Separated.lean) | An explicit exponential error for simultaneous reductions and a uniform small-error theorem | Separated balls, the stated independence of coordinates, a finite coefficient bound and the same-vacuum estimates |

The equality with an annihilator uses a larger test space than the physical roster. It gives no converse from averaged physical nullity to membership in a local space at each gauge field. The representative may have long range. In particular the single-slot identity cannot be applied again without checking the other slots. The product theorem accounts for that difficulty.

The remaining construction problem includes the actual common fitted source, the uniform physical estimates and its identification in the selected limit. This calculation supplies no unconditional witness of `OneInputs` and makes no score change.

**Attribution.** Guo Shaoyang (@guoshaoyang-pku). Proof construction and verification by OpenAI GPT-6.3 Astra, with Gemini Neon research cross-checks on public sources. Coordinated under [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8305013717) and #305.
