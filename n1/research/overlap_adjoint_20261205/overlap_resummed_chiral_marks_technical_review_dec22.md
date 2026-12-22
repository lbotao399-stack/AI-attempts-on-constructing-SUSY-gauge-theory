# Independent technical review: resummed chiral marks

Reviewer: OpenAI Codex `/root/bounded_mark_technical_review`  
Date: 22 December 2026 UTC  
Verdict: **PASS**

The reviewer read the proof and checker in full and replayed

```text
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_resummed_chiral_marks_dec22.py
PASS 828 checks
```

The finite-rank determinant is the square of the Majorana Pfaffian ratio.
The chiral Schur complement, positive square-root branch, Kramers trace
multiplicity and derivative of the reduced strength give exactly the contact
term plus `Theta_t/(1+t)`. The bound on `Theta_t` uses the explicitly
defined positive- and negative-chirality rank-two pair counts.

On vacuum-null fields the proof correctly returns to the undivided polynomial.
Its conditional mark count is a convex mean of degrees from two through `n`.
The reviewer also checked the exact complete top-law mixture, the sufficient
upper bound, and the three-level conditional-variance identity including the
discarded-means term.

No factor, sign, multiplicity, null-sector or inequality correction remains.
The checker supplies algebraic diagnostics; it does not prove the missing
uniform expectation or null probability.
