# Independent technical review: quadratic terminal chiral mixing

Reviewer: OpenAI Codex `/root/bounded_mark_technical_review`  
Date: 22 December 2026 UTC  
Verdict: **PASS**

The reviewer read the proof and checker in full and replayed

```text
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_quadratic_chiral_mix_dec22.py
PASS 7162 checks
```

The Pfaffian mixed derivative has the correct factor and sign. The reviewer
verified from the Ginsparg--Wilson circle and chiral Hermiticity that
`H = D^{-1} - 1` is skew-adjoint and flips chirality. Constant and linear
trace terms vanish for distinct orthogonal pairs; same-chirality mixing
vanishes on the invertible set, while the opposite-chirality term is one half
the squared Hilbert--Schmidt norm of the corresponding block.

The vacuum-null extension is correctly polynomial and uses no inverse:
`Delta_ij = c_ij - p_0 = c_ij >= 0` there. The reviewer checked that the
integrated coefficient is exactly `binom(n,2) Z_0 + Xi_2`, with no quadratic
double counting, and that the complete list law gives the stated factor two
in `E[K 1_{K=2}]`. The definition of every higher coefficient `A_k` is
explicit.

No remaining technical correction was requested. This review does not
assert a bound on the quadratic strength, any higher degree, a terminal gap,
a gate, trajectory, interacting limit, ledger or score.
