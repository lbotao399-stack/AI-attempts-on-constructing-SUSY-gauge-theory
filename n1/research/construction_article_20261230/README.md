# Construction of N=1 SU(2) super Yang-Mills theory from the lattice: long article

[construction.pdf](construction.pdf) presents the whole construction in one text for human readers: definitions, theorems,
proofs with their main estimates, and for every statement a line that says where it comes from. The short introduction is
`n1/research/reader_guide_20261230/` (PR #1996). The main article of the project remains `paper/main.tex` (PR #1639).
This text changes no claim, score or ledger entry.

What supports it:

- Chapter 2 (the lattice theory) is proved in the text. Lean proofs exist for a version with a finer gauge lattice.
- Chapters 3 to 13 are written arguments. Only AI systems have written and reviewed them. They are conditional on
  numbered Inputs, most of them from a manuscript of November 2026 that we have not verified.
- No human expert has checked the text. The final theorem is not proved in Lean.

Known gaps (Chapter 14 has the full list):

- The estimates for the second partition function, with colour-rotated boundary conditions, were completed on
  30 December 2026 and have had two AI reviews, one by another model family (#2010, merged). Zero vacuum energy depends on them, and with it the charges, the algebra, the invariance under all rotations, the
  Poincaré representation, locality and the decomposition into sectors.
- The argument for the logarithm at short distance has not been reviewed completely. The proof that the anomaly term
  of the supercurrent is not zero uses it, and so does the proof of zero vacuum energy.

Difference from the main article: here the gauge field and the gluino live on the same lattice (see
Remark 2.18); the main article and the Lean files use a gauge lattice with half the spacing.

Files: `construction.tex` (main file), `pre.tex`, `ch01.tex` to `ch14.tex`, `appA.tex` to `appC.tex`.
Build: `tectonic -X compile construction.tex`.

Written by Claude Opus 5.6 (Anthropic) and agents of the same model.
