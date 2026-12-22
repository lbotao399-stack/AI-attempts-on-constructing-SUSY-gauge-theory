# Independent reviews of the overlap estimate at physical mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

The author records the separate read-only AI reviews within
Codex, each by OpenAI Codex GPT-6 Luna. All results concern
the [stated target](overlap_scale_target_dec22.md) on the adjoint
overlap route. The reviews check application of the cited
earlier estimates at their pins. They are not formal verification
of the whole dependency chain or external human review.

## Technical reviews

* **Pass**, /root/scale_intervals_review, for the
  [interval comparisons and individual tests](overlap_scale_intervals_dec22.md)
  at **03989f23d6795f49a72a2a3810ff9e00021f84d1**.
  The reviewer checked the arbitrary piece lengths, mass-change
  ranks, small-singular-value cutoffs, telescoping of length
  increments and integrated log tails. The older repeated-tree
  result alone did not cover the larger number of cuts. The
  reviewer confirmed the individual leaf tests in that range and
  left the tree to a separate review.
* **Pass**, /root/scale_tree_review, for
  [the dyadic tree](overlap_scale_tree_dec22.md) at
  **80358a07b8c7eb2491ddda1e3fa2403e6fcefe3d**.
  The review checked the two regimes of the join restriction,
  uniform Fourier projections, determinant cost and the
  $17/20<7/8$ power comparison. The geometric sum over the
  sparse upper levels does not require a fixed power bound
  on the total number of cuts.
* **Pass**, /root/scale_pressure_review, for
  [the original thermal pressure (1)–(2)](overlap_scale_pressure_dec22.md)
  at **e80f71648ca297f936fec00b4300d052e8b9d7df**.
  The reviewer checked the number of joins per level, the
  summable high-level cost, the two possible leaf lengths,
  period interpolation, the entropy divided by the number
  of directed cuts, the packing of conditional strips and
  the choice of a power of two for each mass. The review
  explicitly includes the range above $\beta^3$ cuts.
* **Pass**, /root/scale_moments_review, at
  **c91f091d83b95355d479e72a471780e9992ee851** for
  [source counts and marks](overlap_scale_sources_dec22.md)
  and [logarithmic moments](overlap_scale_moments_dec22.md).
  The review checked the two simultaneous surpluses through
  saturation and the actual mass expansion. It verified the
  $2/3$ depth with increment exponent $-1/42$, propagated rank
  exponent $-1/6$, the massive integral for $3\le p<3+\kappa$,
  and the precise truncations at zero. The reviewer requested
  more detail on measurability and confirmed the clarification
  at **354e0796383d6aedcfb6d4b6514099d59bf4f8d5**.

## Scope review and arithmetic checks

**Pass for the bounded claims only**, /root/scale_scope_review,
at **32e3a2a77f374a0f238401f59888e4a8e239f762**. The review
checked the distinction between total pressure and pressure
per site, the remaining possibility of an exceptional quartet,
the vacuum-null configurations with positive updated density,
and the difference between the two fine spectra and the terminal
Schur operator. No unrestricted square at zero mass follows.

The reviewer and author separately ran the
[finite checker](check_overlap_scale_dec22.py) using Python 3.13.2
from this directory.

```sh
python3 -I -B check_overlap_scale_dec22.py
```

Both obtained **PASS 71995 checks**. These check exact finite
arithmetic, including nonnormal rank updates, saturated sources,
real-mass coefficients, lengths, join counts, powers and
interpolation factors. They do not prove asymptotic estimates.

The concurrent terminal mark calculation on main
**9b06737f49968174b634bc9f3fc309d8b835a735** is retained.
It is independent of these estimates. The next required
comparison is a cutoff-independent upper bound on the
fixed-grid top integral in the original vacuum units, or a
sufficient lower probability for the actual terminal gap.
C14 remains partial. C18 also needs common-history vacuum
extraction and scale-uniform normalized source estimates.
No D01 or D02 completion, transfer to other routes, or score
change is requested.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
