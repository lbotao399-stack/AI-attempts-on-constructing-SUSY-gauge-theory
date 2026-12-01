# Reviewed nonlinear reference and normalized compact histories

Human operator: Li Botao. AI contributors: ChatGPT, GPT-6 Astra Pro,
coordinating agent and the separately tasked agents
quartic_reference_review and quartic_full_space_review.
Date: 24 November 2026 (America/Los_Angeles).
Issue #68; Wilson–Majorana, C14/C15 interface. Publication base:
8316bf4e302d1e3c734f433907e174c983628666, whose assessed score is 40/100.

## New analytic results

| Result | Proof | Exact scope |
|---|---|---|
| Full nonlinear classical reference | [Nonlinear variational reference](nonlinear/nonlinear_variational_reference.md) | The exact compact infimum has an analytic, exponentially local chart about every flat terminal field, with arbitrary compatible holonomies. Radius and local bound are uniform in volume at each fixed depth. |
| Complete normalized history complement | [Grouped-history complement](grouped_history_complement.md) | Actual normalized 81-path kernels, every compact history, explicit unconditional and prescribed-terminal denominators, and every Majorana source coefficient. |
| Signed conditional normalizer | [Flat-terminal theorem](signed_flat_terminal_history.md) | At a flat terminal argument with the specified thermal holonomy, the complete reference normalizer is positive and its absolute-to-signed ratio is at most three on an explicit finite-volume coupling domain. |

The original axial quartic calculation, full nonlinear axial reduction, and
sixth-order obstruction remain unchanged in the parent directory.
The new nonlinear theorem treats all non-Abelian coordinates; it supplies
a reference beyond the finite Taylor repairs ruled out by those earlier
obstructions.

The complete history constant is exactly
\[
27^4\,48\cdot448(189\sqrt2/2)^2=204111709788672.
\]
Consequently a failed initial-plaquette or actual interlevel-link test
costs at least
\[
\frac{c\varepsilon^2}{5715127874082817}.
\]
Here \(c\) is the inherited lower Wilson-action comparison constant and
\(\varepsilon\) is the actual grouped-domain chord threshold.
The proofs retain the Haar volume and every original kernel denominator
before turning this energy bound into a normalized probability estimate.

The separate history reviewer contributed the improved nested-forest
constant
\[
C_k=\min\{3408\cdot48k\,2706^{k-1}+54,\;
347806353479897088\,k\},
\qquad
C_{64}=22259606622713413632.
\]
The coordinating author independently checked that derivation.
The bound applies to the actual complete history energy. It is not
substituted into the distinct curved relative-action comparison in the
nonlinear reference proof without an additional argument.

## Reviews and finite checks

- [Independent history review](grouped_history_independent_review.md)
  checks both normalizers, compatible nested frames, all winding transports,
  the complete Pfaffian error and every source degree.
- [Independent nonlinear-reference review](nonlinear/independent_review.md)
  checks the full Hessian inverse, coefficient algebra, global minimum,
  and volume/depth quantifiers.
- [Integration and scope review](integration_review.md) records the exact
  contribution of each author and the unchanged milestone conditions.

Run from this directory:

    python3 -I -B verify_grouped_history_bounds.py
    python3 -I -B verify_nested_history_frames.py

Both exact replays pass. The first evaluates 26,568 actual ordered path
products and 39,852 plaquettes on its two declared complete test fields.
Those are two one-step tests, not one composed two-step history.
The separate nested-frame calculation checks all 26,244 fine links,
324 intermediate links, four terminal links, and 26,244 endpoint
conjugation identities in one complete two-level noncommuting example.
The certificates state their finite scope; neither replaces a compact
integral or certifies analytic uniformity.

## Remaining conditions

The nonlinear chart's constants depend on depth. The normalized history
and signed-flat-terminal bounds depend on the starting volume and group
length. A uniform curved terminal signed normalizer, the retained-fermion
scalar body, the actual complete interaction and source radii, and their
critical mass trajectory still require proof.

These are separately reviewed AI mathematical contributions, not external
human refereeing or formal verification. They add no standalone milestone
completion points. B08, C14 and C15 remain subject to their original full
criteria; the verified Wilson score remains 40/100.

## Curved terminal chart

See the [separately reviewed zero-free complex chart](terminal_chart/README.md) for the complete signed reference, all original source coefficients, moving-event comparison and conditional full-interaction stability at the unchanged kernel width. This continuation proves no milestone completion.

## Complete history Hessian estimates

The [reviewed scale-history packet](scale_history/README.md) now separates the classical and normalized finite-width operators exactly. The classical Euclidean inverse grows linearly with depth, as shown by a complete internal test vector; a different domain/range estimate remains uniform when force norms are summed over levels.

For the complete normalized kernel, a new strict curvature-dissipation identity controls every tangent history by its initial Wilson curvature, all transition residuals and all path variances. This proves a uniform flat-center gap for the full independent internal Hessian, with no field mode removed. The inverse of the actual scalar-weight Hessian is bounded by 4,844,652,837 on the common-width interval from zero, excluded, to one quarter, included, with original Haar measures held fixed.

The [starting-reference corollary](scale_history/starting_reference_gap.md) supplies exact bounds for the pinned positive compact reference and actual classical variational reference. Its hypotheses remain explicit for any other proposed reference. It does not replace the separate positive-cut Hessians, integrate the full compensated interaction, or prove a common nonlinear chart or milestone completion.
