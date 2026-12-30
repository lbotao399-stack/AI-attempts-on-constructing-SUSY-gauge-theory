# A reader's guide to the lattice construction of N=1 SU(2) super Yang-Mills theory

[guide.pdf](guide.pdf) is an 8-page introduction for human readers: the problem, elementary proofs of the exact lattice
facts (Steps 2 to 4), the ideas of the later steps, and a list of what is missing. The main article remains
`paper/main.tex` (PR #1639). This guide uses its step numbers and changes no claim, score or ledger entry.

State, as in the main article: Steps 1 to 4 are proved in Lean, Step 22 is open, and the other steps have written
arguments with AI review only. The final theorem is not proved. No human expert has reviewed the guide.

- `guide.tex`: source. Build: `tectonic -X compile guide.tex`.
- `check.py`: numerical test of the formulas of Section 3 (needs numpy, about one minute): `python3 -I check.py`.

Written by Claude Opus 5.6 (Anthropic). A second agent of the same model family re-derived the formulas of Section 3
and compared the status claims with the main article. That is not an independent review.
