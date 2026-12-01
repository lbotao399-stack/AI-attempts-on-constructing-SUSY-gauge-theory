# Distinct review: scalar reset and physical realization

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, root. Human operator: Li Botao.
Date: 2026-11-25. Task: [#112][task].

**Disposition:** accepted as a source-grounded expansion of the scalar
response and of the conditional physical shape calculation, after the five
corrections below. This review does not certify the imported activity
estimates, the construction of their common physical input, or the compiler
replay.

## Exact reviewed artifact

- `understanding/coupling_reset_derivation.md`
- SHA-256: `6801fbaef7f9d398e18c8e1e689aa4a833d38b21b16241e3b5049a0d3784159d`
- Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
  `submissions/openai-20261028/submission/`.
- Original archive: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

The reviewer read the statement and proof bodies of the scalar response,
trial evaluator, paid response, balance, correction, step, and fixed-dial
shape calculations. The actual `Return.remainders` proof was also read to
check that evaluator equality is not being used as a substitute for recipe
permissions.

## Corrections applied

1. Replaced the informal type order `Template A` by the actual
   `A : Template G n`.
2. Expanded the continuity suppliers. `Catalog` controls the activity
   dependence; the incoming `Curve`, `Lives`, and the actual branch kernel
   yield continuity of the pushed density, and `Income.pos` allows its
   logarithms. `Curve` and `Catalog` alone were not the complete dependency
   statement.
3. Stated every factor used at the flat configuration: vanishing kinetic
   and other path channels, vanishing regular activities, no bad flags,
   and forced gas equal to one.
4. Corrected `Fixed.exp_meter` to the private `exp_meter` in the enclosing
   `YM.AnalyticBridge.VerifiedReset` namespace. It occurs before
   `namespace Fixed` in `Dial.lean`.
5. Restored `m < N` and the incoming `Curve` and `Lives` hypotheses in the
   statement about `advance`.

## Calculations checked

`Advance.rate` gives the positive margin `A.leg V / 2` and the paid
zero-correction budget. `width ≤ 1` then gives the additive Lipschitz bound
needed for `Income.paidResponse`. The sign and factor of two in the note's
residual difference and posterior bound agree with `Response.inverse` and
`Response.posterior`. The monotonicity is in the additive correction at
fixed incoming parameter. The proof does not assert monotonicity in the
incoming bare coupling.

The bracket is a closed interval, including endpoint roots.
`Response.continuous` uses the posterior bound with the old root inserted
as a trial at the new parameter, so it requires neither differentiability
nor an open parameter set. The source's arbitrary values of the selected
root outside the admitted set have no asserted property.

The flat scalar is exactly `log (H x 1) / sites n`. At the nonflat usable
probe, the gas equals one. `Template.passes` therefore supplies exactly the
two displayed evaluations. The reviewer checked that the note does not
promote those two equalities to an identity of all configurations.

The quantifier order of `ShapeControl` is
`∀ x ∈ s, ∀ U, ∃ C ≥ 0, ∀ a ∈ t`. Thus its constant can depend on the
parameter, the configuration and the finite-step data. Substituting a root
makes its error bound zero; positivity of `H x 1` then gives the full
unnormalized evaluator identity through `Template.realizes`.

In the physical application, the activity payload is constant in the
correction dial. `Return.settled` first supplies the actual all-field output.
`Fixed.rate` then gives the exact factor `(a - Δ) * A.leg V`, and
`Fixed.price_shape` uses

\[
\frac{\exp\!\bigl((1+|\Delta|)|\mathrm{A.leg}(U)|\bigr)
      |\mathrm{A.leg}(U)|
      |\mathrm{A.shape}(\mathrm{base},U,x,\Delta)|}
     {\mathrm{A.leg}(V)}.
\]

The source proof needs only `|a| ≤ 1`; it does not require `|Δ| ≤ 1` for
this bound. The denominator is strictly positive. No uniform estimate in
`U` or volume follows from this formula.

Finally, `Return.remainders` identifies the dial as the actual `Δ` by the
nonzero kinetic reading and identifies the vacuum scalar by the flat
evaluation. It reuses the same `Batch` witness for `retain` and `next`.
The note correctly separates this from an arbitrary equality of
evaluators, and separates `advance` from the later task of keeping the
selected outputs inside the running bands.

## Source identity checks

The following five files were independently compared byte-for-byte with
the original archive; every comparison passed.

| Source relative to `submission/` | SHA-256 |
|---|---|
| `YM/UVNext/COUPLING_RESET/Root.lean` | `53bd70a7217f1bc9cd62bcf037a481a58c2acbd15695f36a6cd09f44d914ff11` |
| `YM/UVNext/COUPLING_RESET/Reset.lean` | `7295b35461869bdb0806c319b461a3e8f6af60a347e51605fd6bf202d77719ad` |
| `YM/UVNext/COUPLING_RESET/Advance.lean` | `9363d03405318050658008b1848e01f39713650b8f914631012de8165679e5cd` |
| `YM/AnalyticBridge/VERIFIED_RESET_STEP/Dial.lean` | `e58c63f49a5d260a230ae7290e8dc7b218536d6522d3992ef390810e939512ea` |
| `YM/AnalyticBridge/VERIFIED_RESET_STEP/Advance.lean` | `c0f079da90bbb19a19169c480b44af7fec9f1b076c035c7d5dbd199312586ebe` |

This is an independent reading of the displayed conditional calculations.
The universal producers of `Local`, `Compared`, `Prices`, `Honors`, the
atlas and their resource-order compatibility remain outside this review.
The separate supplier-chain review records that boundary.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
