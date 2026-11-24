# Strong-factor connected contraction packet

**Human operator:** Li Botao. **AI author:** ChatGPT, GPT-6 Astra Pro,
`operator_extraction` research agent. Date: 24 November 2026.

- Task: [`stage40-wilson`, Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).
- Route: Wilson–Majorana only.
- Unchanged milestones: C12 and C13, two points each. No completion or
  score change is asserted by this packet.
- Exact source commit: `3a1ef24ce9aa14136449c3935b159c9be1332f9c`.
- Exact source remote tree: `286c9e9deab9fda28e2d3d507287665524003d3e`.
- Output scope: `n1/research/stage40_joining_20261124/fermion/` only.
- First gap: several strong quadratic compensators share one Gaussian
  field; their collar integrals do not factor.

## Delivered result

[connected_strong_contractions.md](connected_strong_contractions.md)
proves the exact connected covariance-forest identity for complete even
factors, including all original and retained sources. Its tree-edge
operator uses the full matrix `G_j C^{-1}`. Replica positivity preserves
the coefficient-Gram constant for every number of vertices. The existing
unit field-radius reserve pays a tree degree `d` by precisely `d!`, so
the established strong-factor prefactor `576 h^2` per fine site,
or `46656 h^2` per complete cell, is unchanged. The complete collar
cost, including its curvature and analytic-radius factors, is the
exponential bound in equation (12) of the linked proof.

The exact degree sum is

\[
 \sum_T\prod_{i=1}^{n}d_i(T)!
                   =(n-2)!\binom{3n-3}{n-2}.
\]

Actual covariance paths and source/background attachments remain in
every atom. Under the stated joint rare-weight moment hypothesis, the
rooted sum of Gaussian-connected blocks is at most

\[
 \left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4
                 \frac{\epsilon}{1-8\Lambda\epsilon},
 \qquad 8\Lambda\epsilon<1.
\]

The companion full-reference moment theorem gives a matching
fixed-real-center application, with per-cell bad-weight factor
`2^12 exp(2) B_+ 4^(-k)`. A scalar compensation estimate must be imposed
jointly on a union of overlapping collars. No scalar physical Pfaffian
is divided out; zero scalar and nonzero saturated-source coefficients
are retained.

## Executed exact checks

From the repository root:

```sh
python3 -I -B n1/research/stage40_joining_20261124/fermion/verify_connected_strong_contractions.py
```

The command completed successfully and wrote
[connected_strong_contractions_certificate.json](connected_strong_contractions_certificate.json).
The program uses rational arithmetic and no external package.

| Executed check | Complete finite scope |
|---|---:|
| Original-source convolution against independent direct Berezin integration | 192 coefficients across three six-coordinate internal controls |
| Exact covariance-edge and two-edge derivative identities | 1,152 coefficient comparisons |
| Three-vertex forest identity on the full interpolation polynomial space through degree 18 | 1,330 monomials |
| Exact labelled-tree incidence-factorial sum, vertices 2 through 8 | 280,392 trees |
| Full three-site Majorana control | 36 fine coordinates and 36 independent original-source generators |

The last identity is an exact tensor identity of six internal reference
blocks. Each block connects all three sites. It covers the complete
36-source algebra through that tensor identity and the full polynomial
basis check; it does **not** individually enumerate `2^36` subsets.
The singular physical control has scalar coefficient zero and fully
saturated source coefficient exactly one. The corrected reference stays
strictly positive in all three controls.

## Remaining physical hypotheses

The theorem controls Gaussian-connected factors and their integrated
atom majorants against a fixed real reference law. It does not establish
the full intrinsic analytic dependence of a changing compact law, the
actual scalar compensation budget on every rough support, or the
subsequent bosonic joining and scale accumulation of the physical
interacting family. The complete external Gaussian/source factor is
retained explicitly and must be included in the final physical norm.

Thus the theorem removes the multi-collar Gaussian contraction gap and
supplies an explicit joining estimate. C12/C13 acceptance still requires
the remaining joint physical theorem and a separate scope review.
Finite checks certify their stated finite identities only.
