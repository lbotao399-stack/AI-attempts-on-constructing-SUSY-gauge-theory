# Separate AI scope review: complete blocked Majorana determinant

Reviewer: ChatGPT, GPT-6 Astra Pro, `joint_ward_flow` agent.
Human operator: Li Botao. Date: 26 November 2026 (Asia/Shanghai).
Author reviewed: `susy_cancellation` agent and coordinating parent.
This is a separately tasked review by the same model family, not external
human refereeing or formal verification.

## Reviewed claim and outcome

**Pass at the written bare-block scope**, after the Pfaffian-normalization
correction identified below. The theorem applies to the complete real
compact-link fine fluctuation operator `D_W(m)+Q^dagger Q`, with the pinned
centered raw average, original thermal signs, all spin and color entries,
and `|m|<=1/108`. The local physical source and interacting conditional-law
suppliers remain unproved; C15 is not accepted and no points are awarded.

## Independent analytic checks

1. Starting from `B` positive Hermitian and `G` anti-Hermitian, I rederived
   the quadratic-form identity
   `<v,[B,G]v>=2 Re<(B-<v,Bv>)v,Gv>`. The interval `[b,M]` gives
   `<B^2> <= (M+b)<B>-Mb`; minimizing the resulting ratio gives the exact
   relative bound `(M-b)/(M+b)`. The inequality does not require commuting
   matrices. Substitution `b=m+1/54`, `M=m+9` yields precisely
   `485/(487+108m)<=485/486`.
2. I checked `L^dagger L=A+E`, `L L^dagger=A-E`, the unchanged chiral
   conjugation of `A,E`, and hence the absence of every odd full trace.
   The logarithm relation uses determinants and similarity, not a false
   noncommutative sum-of-logarithms identity. The factors `1/4` and `1/8`
   are correct for the Majorana magnitude. The geometric tail and the
   constants `236196/971` and `59049/1942` follow exactly.
   I inspected the final volume clarification (13a): the full matrix has
   dimension `12V`, so `Tr X^2<=12V q^2`, and division of the tail in
   (13) by `V` gives exactly `3q^(2n+2)/(2(n+1)(1-q^2))`. The total
   logarithm remains extensive; only the convergence ratio and displayed
   per-site tail bound are volume independent.
3. I found and requested correction of the initial claim that the
   normalized Pfaffian at `t=0` was `(det B)^2` when `B` already acts on the
   full spin/site/color space. The corrected text uses `sqrt(det B)>0`.
   Spin independence and positivity fix this orientation; continuity of the
   nonzero Pfaffian along `B+tG` then gives the stated sign. The full ratio
   `det(A)^(1/4) det(1-X^2)^(1/8)` and the separate physical kernel scalar
   preserve the original normalization.
4. I differentiated both determinants directly and checked the complete
   first-mark and two-mark expressions. In particular the subtraction
   `-Tr(alpha_v alpha_u)/4` is necessary. I independently expanded the
   parity-even terms using `Y=Z-XZ`; the resulting three coefficients are
   `z^2 q^2(3-q^2)`, `2z^2 q` for each mixed pair, and `z^2(1+q^2)`.
   All products retain their order. The formulas for the differentiated
   average contain every `Q_u`, `Q_v`, and `Q_uv` term.
5. For the adjoint-flat case, the internal Neumann Wilson eigenvalues
   `0,1/2,3/2`, together with the complete cell average, give the lower
   bound `B>=m+1/2`. Dropping external nonnegative edge terms is valid.
   The block average still fails to commute with the central derivative;
   no claim of zero `E` on all flat fields is made.
6. I checked the order of every factor in the full inverse formula.
   It is the identity `(L^dagger L)^(-1)L^dagger`, with no restriction of
   the original source rows or physical zero-mode sectors.
7. I independently expanded the complete Gaussian source identity in
   equation (23). With all odd source coordinates on the left,
   `J^T=sqrt(3) chi^T C_c Q+eta^T F` produces the negative quadratic
   `-J^T(C_f L_op)^(-1)J/2`. Expanding it gives the positive mixed term
   `sqrt(3) eta^T F L_op^(-1)Q^dagger chi` and the negative original-source
   contact `-eta^T F L_op^(-1)C_f^(-1)F^T eta/2`. The quadratic retained
   operator is precisely `3-3Q L_op^(-1)Q^dagger`, and the scalar remains
   `3^(-6V_c)`. This is the inherited complete bare Gaussian identity;
   no interacting source theorem is inferred from it.

## Independent replay

Executed:

```sh
python3 -I -B /workspace/scratch/c0513c546d32/cancellation_draft/verify_blocked_determinant.py
```

The exact arithmetic replay passed. It checked the all-field and flat
constants, a 24-dimensional sharpness fixture with all four spin and three
color coordinates, and the noncommuting mark identities in a complete
12-dimensional adjoint-shift fixture. The sharp fixture gave
`X^2=9/25 I`, normalized Pfaffian `262144`, comparison factor `1000000`,
and ratio `4096/15625`. The full flat block commutator had squared
Hilbert–Schmidt norm `4/3`. Omitting the comparison response, interchanging
the resolvent order, or dropping the two crossed average-derivative terms
was detected by the verifier.

The final replay exited with code zero after the receipt's displayed
commutator entry was corrected to `(0,0)=-1/3`. The originally mislabeled
zero entry did not affect the nonzero commutator or its `4/3` squared norm.

The reviewed final source hashes (SHA-256) are:

| File | SHA-256 |
|---|---|
| `blocked_determinant.md` | `9dc790142c09cf7eec2c85a8cf08dfaacde7e4d4f34865f5c4a5685f23e18beb` |
| `verify_blocked_determinant.py` | `46cf13a48b8aff8d9b5d3c0bdee1af546f16b1905fb2280ad952be51a82a9891` |
| `blocked_determinant_certificate.json` | `24fbd6d716eee3cdcf68ca08a41718d6adc241248f86db156375f3c5e9e5abd2` |

I also read the verifier independently: its one-site matrix and polynomial
average tests are algebraic controls, expressly not admitted full lattice
models. The field/volume statements rely on the written proof and the
pinned bare-block hypotheses, not on these finite fixtures.
The final replay includes the added direct sharp-fixture determinant
checks `det(B+G)=262144^2` and `det(A)=1000000^4`; it exited zero.

## Remaining scope

The cancellation follows from the complete chiral conjugation identity;
it is not by itself a supersymmetry-specific gauge–ghost–fermion determinant
cancellation. The comparison operator retains the even non-Abelian spin
curvature. Its relationship to the actual gauge Hessian, a complete local
activity decomposition, normalized connected responses under the actual
interacting law, and preservation of the interval after later blocking
remain open. Trace positivity does not imply pointwise local-density
positivity or spatial decay. These exclusions are correctly stated in the
reviewed note.
