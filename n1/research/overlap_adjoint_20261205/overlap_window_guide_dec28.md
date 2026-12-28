# Original overlap spectral windows for physical sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **4804af797280763269ea97a40441956a91b60fb4**.

## Result and reading order

Start with [Physical, §1](overlap_window_physical_dec28.md#1-statement)
and the [separate scope decision](window_physical_scope_dec28.md).
They refer to the [D01.2 requirement](../../milestones/catalog.md#d012)
and the [definition of the split](../../milestones/spectral_sources_1_11.md).
The first missing estimate was the original sharp positive-height remainder
with retained physical insertions, including the opposite-Weyl component.

Fix a selected period on the common massless trajectory and a physical
threshold $b>0$. Use the **same delayed physical prescription** for
all sublists. In the spacing limit every term with at least one
high line vanishes. The all-low term converges to the uncut
renormalized answer, which can be nonzero. Then take $b$ down to
zero and only subsequently use the selected volume limit. The claim
assumes the hierarchy cited in Physical, including the November
manuscript at `6ca21d98b4022263fd7f2a3de5b5913b8495ee02`.

The argument starts at `a7e8af46723c0a1bdd1ba3c8e949cfea551c8836`.
The sixteen proof notes below have exactly the blobs reviewed at
`2947ddc284c968fcac25f5bdc8f4622e4ec9a10c`. The
[scope decision](window_physical_scope_dec28.md) gives the blob list.
Each line ends in the corresponding technical review.

1. [Rows](overlap_window_rows_dec28.md),
   [Tangent](overlap_window_tangent_dec28.md),
   [Isometry](overlap_window_isometry_dec28.md) and
   [Residue](overlap_window_residue_dec28.md) construct the measured
   comparison row and check its two pole readings.
   [Review](window_polar_review_dec28.md).
2. [Odd](overlap_window_odd_dec28.md),
   [Return](overlap_window_return_dec28.md) and
   [Product](overlap_window_product_dec28.md) propagate the whole
   odd error and control the accumulated comparison.
   [Review](window_product_review_dec28.md).
3. [Joined](overlap_window_joined_dec28.md) and
   [Gain](overlap_window_gain_dec28.md) treat two measured letters
   and the opposite fine pair on one history. The joint term is
   essential to the square bound.
   [Review](window_joined_review_dec28.md).
4. [Interval](overlap_window_interval_dec28.md) and
   [Probe](overlap_window_probe_dec28.md) pass to the increasing
   schedule, retaining one error with the whole exterior vector.
   [Review](window_interval_review_dec28.md).
5. [Measured](overlap_window_measured_dec28.md),
   [Edges](overlap_window_edges_dec28.md) and
   [Cuts](overlap_window_contacts_dec28.md) remove positive-height
   endpoints against the undivided remaining word. This preserves
   kernel saturation, the incident terms and the shared birth terms
   with the original normalization. Multiple pairs may use the
   same height.
   [Review](window_edges_review_dec28.md).
6. [Diagonal](overlap_window_diagonal_dec28.md) and
   [Physical](overlap_window_physical_dec28.md) select the common
   trajectory and then the common measurement level. They apply the
   bound to the renormalized fields, mixing and contact tests, including
   the six spin pairs and the twenty-four clover–spinor components.
   [Review](window_diagonal_review_dec28.md).

OpenAI Codex GPT-6 /root/contact_review provided those six technical
reviews. OpenAI Codex GPT-6 /root/xugap_review reviewed the complete
criterion after a preflight on the proposed method, as disclosed in
the signed scope decision. Both are internal same-family AI reviews.

## Finite replay

From this directory at `b5cc62fa2ca02499d6a464cff8d84739ff3d3d6a`,
Python 3.12.14 and NumPy 2.3.5, Linux, one OpenBLAS thread.

```sh
export OPENBLAS_NUM_THREADS=1
python3 -I -B -W error check_overlap_window_gain_dec28.py
python3 -I -B -W error check_overlap_window_edges_dec28.py
```

* Gain passed 6,371 checks including 134 input pin comparisons and
  291 high complements. During development the path-gradient test
  exposed a sign error, and the matrix test exposed a coefficient
  ordering error with noncommuting factors. The corrected diagnostics
  retain the gradient and matrix comparisons.
* Edges passed 17,789 checks in 33 groups including 124 input pins,
  11,264 comparisons to original bordered Pfaffians, 528 separate
  low exponentials and 182 direct sharp projections. The tests
  include nonzero singular words, threshold equality, repeated
  heights and incident terms on kernel examples.

The numerical checks exercise finite algebra. The estimates and the
choice of limits are written arguments. In particular, moving a
filtered composite to microscopic birth would require another
comparison. Arbitrary variation inside a composite low term, a
volume-first assertion, uniqueness across selections and a Hamiltonian
gap are outside the result. No score file changes here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
