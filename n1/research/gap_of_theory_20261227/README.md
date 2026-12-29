# From the claimed properties of N=1 SU(2) SYM to a mass gap

For [issue 1085](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1085).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. 29 December 2026 UTC.

## Target

`GoT.GapOfTheory : ∀ T : Theory, SYM T → MassGap T`, in [GoT/Defs.lean](GoT/Defs.lean).

`SYM` collects what the research notes claim about one sector of the constructed theory: spectrum and vacuum, graded local fields,
four supercharges, the anomaly multiplet, the two-field expansion, the chiral ring relation and a nonzero condensate.
[NOTES.md](NOTES.md) gives the source of each clause and where our wording differs from the notes.

**`GapOfTheory` is proved from `SYM`**, as `GoT.gapOfTheory` in [GapOfTheory.lean](GapOfTheory.lean). It has no further hypothesis and uses
only `propext`, `Classical.choice` and `Quot.sound`. The proof builds the premises of the conditional gap theorem of this repository
(`mass_gap_h1_native_point_transfer_20261228`) from the clauses of `SYM`. [PREMISES.md](PREMISES.md) says where each one is proved.
The estimates of that theorem are the work of Shaoyang Guo with GPT-6.3 Astra and others in this repository. They are imported, not repeated.

- `GoT/`: the statement, its first consequences and general lemmas.
- `WardDag/`: the intermediate statements. `WardProof/`: their proofs, one file each. `WardLib/`: lemmas for them.
- `WardLib/Glue.lean`: `GlueLemma.gap_of_spacelike_tensors`, the gap from two-field data at spacelike separation.

**Status of the check, 29 December.**

- An audit by a separate AI session of the same model family rebuilt all 2107 modules from source at `--trust=0`, with no failure. It then
  ran the theorem and the 71,184 constants below it, Mathlib included, through the Lean kernel again from an empty environment. This is
  the same kernel program, not an independent one.
- The public command below also rebuilt all 2107 modules from an empty directory, with no failure (6110 s, 80 jobs). Its objects have the
  same bytes as those of the audit. That run used the first version of `verify.py`. The present version ran its new last step, the kernel
  replay, on those objects and passed (958 s). It has not yet done both parts in one run; the way modules are compiled is the same.
- The proof uses every clause of `SYM` except `J_dim`, `Θ_dim` and `Θ_conserved`.
- The intermediate statements were read by separate AI sessions of the same family. The proofs were checked only by Lean.
- A review by a different model family (Gemini) found no defect in the chain of proof, no hidden conclusion and no contradiction in `SYM`.
  It broke the first `verify.py` with hostile sources in three ways, none of which occurs in our files. The script now ends with a replay
  through the kernel, which refuses all three. Findings and answers: [REVIEW_GEMINI.md](REVIEW_GEMINI.md).

## Scope

- `SYM` is a hypothesis. Nothing here shows that the lattice theory satisfies it, or that any theory does.
- `SYM` does not mention the lattice or the gauge group. A proof of existence must supply that link. It is indispensable: a free massive
  theory probably satisfies `SYM` too ([NOTES.md](NOTES.md), section 4).
- `SYM` contains no locality of bounded operators.

Two clauses are separate inputs that the construction must prove. The conditional gap theorems of this repository do not supply them.

- **`condensate`**: `v ≠ 0` for the `φ` of the anomaly equation, in the given vacuum. For the lattice theory this still needs the
  source-weighted RG and normalization of U1 and the transfer to the same vacuum.
- **`stress_charge`** for every local field. It rests on Operators Theorem 4 (8), (9) and the Jacobi identity (the source bridge),
  which is an input independent of the multiplet case.

`GapOfTheory` is therefore a conditional result about an abstract sector, **not a mass gap of the lattice theory**.
No score or milestone change is requested.

## Check

Lean 4.19.0 and the built Lake dependencies of `n1/research/mass_gap_formal_20261227` (`lake exe cache get` there). From the repository root:

~~~sh
python3 n1/research/gap_of_theory_20261227/verify.py --jobs 8
~~~

It rebuilds every module of this repository that the proof uses from source with `--trust=0`. Then it sends the theorem and everything below
it, Mathlib included, through the kernel again from an empty environment, and checks the type and the axioms. [BUILD.md](BUILD.md) has the options.

[REVIEW.md](REVIEW.md) is an AI review of the two clauses added on 29 December, by the same model family as the author. It read the
Lean 4.32 text. The 4.19 text differs from it in one notation, one instance and two proof steps, none of which changes a clause.
