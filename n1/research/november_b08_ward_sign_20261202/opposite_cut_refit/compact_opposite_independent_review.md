# Independent review of the complete compact opposite-cut test

2 December 2026. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, distinct internal agent
`/root/transverse_density`. Author reviewed: `/root`.
Task `cliff40-16`, Issue 150, existing PR292.

**Verdict: PASS at the stated scope.** The complete compact ordered leading
coefficient has the two certified opposite-cut improvements in
`compact_opposite_cut_test.md`. The review and fresh replay establish no
interacting sign at `beta=4 log N`, no additional all-period theorem, and
no score increment. This is a distinct internal AI review, not an
independent human review.

## 1. Frozen files and independently fetched sources

| Reviewed file | SHA-256 |
|---|---|
| `compact_opposite_cut_test.md` | `ad938185becdcfdf2e3c503f3cd9df1efe57cc67af0243b53229ff63767c1ef0` |
| `verify_compact_opposite_cut.py` | `77d1650f48de249d6b156c3b6bafba1a02d1f8fb9c71d47b050325da786b913c` |
| `compact_opposite_sources.json` | `e2f08c7d170179790efc34f8395a2fd7ca1e865b5eedbdf85f86eb1d8aa24b3e` |
| `compact_opposite_receipt.json` | `e354356659de16825d58d0892e91049dc26377fafb4e355aafbb9a639595a335` |

The reviewer independently fetched all three source files from their
immutable GitHub commit
`b598450bd1cd74a22597e4b5b17528f2383b9962`, into a separate cache. Their
byte counts, SHA-256 hashes and Git blob hashes agree with the source
manifest. The source proof, original seven-moment implementation, and
176-bit arithmetic implementation were read independently.

An abstract-syntax-tree comparison also verifies that the new
`full_compact_moments` body equals the published complete-moment body
after exposing the separation as an argument and adding its domain
assertion. No source term was changed in that extension.

## 2. Mathematical checks

The original Ward weight is formed once at `t=N/3`. The code applies
its two complete traced eigenvalues at all three cuts, without replacing
them by the weights of either shifted cut. Both original eigenvalues
are certified strictly positive. These two readings are the inherited
trace representation of the complete four-output spinor source; no
physical output is removed.

The new residual square keeps all seven complete moments. In particular,
its derivative interference is exactly the weighted derivative paired
with `chi^E-chi^B`: twice the electric/full derivative reading minus the
full-current derivative reading. Its last term retains both diagonal
electric/magnetic entries and minus twice their mixed entry. The original
compact spatial-zero covariance is retained in all relevant readings.

For the frozen original weight, the null-reader overlap contains

\[
G_+(t)\partial_0^cc_1(s)
-(\partial_0^cc_1(t))G_+(s).
\]

This is the computed `cross_slope`, including its sign. It is zero at
the original clock, while the independently certified opposite-cut
values are strictly negative. The complete minimizing scalar is that
cross-slope plus `3/4` times the difference of the weighted electric and
magnetic squares, divided by the full weighted current square. The
compact covariance makes these integrated entries real. The general
complex coefficient is retained in the companion theorem.

Completing the scalar square gives the difference between an unchanged
original scalar and the refitted opposite scalar as the opposite-cut
current square times their squared difference. The checker evaluates
this positive gain both from that formula and from the difference of
the complete residual squares. The certified intervals overlap, and
both computed differences have strictly positive lower endpoints.

The reader and residual cuts sum to `2t`. The full trace pairing
therefore remains the pairing at `t`, by the companion placement
identity. At `N=36` the shift is `-1/2`; at `N=96` it is `-2`. Each
four-step norm has positive remaining arc powers. The half-integer
shift is admitted by the positive-transfer functional calculus and
uses integer norm cuts. No inverse transfer estimate is introduced.

The original heavy pairing is computed independently at `t`, as the
original derivative square plus `3/2` times the complete Ward numerator.
Its square is certified strictly below the opposite-cut Cauchy product.
This also checks the orientation of the fixed pairing and the factor
`3/2`; no pairing evaluated at a shifted physical clock is substituted.

## 3. Fresh exact replay

The reviewer ran

```sh
python3 -I -B verify_compact_opposite_cut.py \
  --source-cache compact_review_source_cache --period 36 96 \
  --output compact_opposite_independent_replay.json
```

The replay passes for both periods, at three cuts per period. Each
cut retains exactly `N^3` spatial modes by certified permutation and
reflection multiplicities, all four temporal orientations, and both
complete traced reader values. The exact outward interval operations
use integer arithmetic; Machin's formula and signed alternating
remainders enclose the trigonometric inputs, and integer square roots
and integer powers enclose the pole and thermal factors.

With the common denominator `10^12`, the fresh ratio enclosures are

| `N` | Equal-cut ratio | Opposite-cut ratio |
|---|---|---|
| 36 | `[397285775930,397285775931]/10^12` | `[380225993217,380225993218]/10^12` |
| 96 | `[105748528517,105748528518]/10^12` | `[95548128558,95548128563]/10^12` |

Their lower-minus-upper separations are respectively

\[
\frac{17059782712}{10^{12}}>0,
\qquad
\frac{10200399954}{10^{12}}>0.
\]

The original and opposite scalars, cross-slope contributions, exact
refitting gains, and original pairing enclosures all agree with the
author's receipt. The fresh replay receipt is byte-for-byte equal to
the author's deterministic receipt.

## 4. Attribution and score scope

The scalar opposite-cut bound is inherited from PR268. The complete
original source moments and compact covariance are inherited from the
published initial-clock proof. The contribution reviewed here is the
exact quantitative test of the complete frozen-weight refit at the two
specified periods, including the cross-slope term and the unchanged
original pairing.

Neither this certificate nor its independently checked inequalities
compare the interacting residual to its compact leading coefficient
at `beta=4 log N`. The required complete interacting source estimate
and original slope positivity on that ray remain unpaid. Thus these
tests do not complete B08.3.3 or justify increasing the score.
