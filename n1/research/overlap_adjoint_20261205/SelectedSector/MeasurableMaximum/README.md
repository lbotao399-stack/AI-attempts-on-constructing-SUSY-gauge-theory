# Measurable maximizers for the original U1 source functional

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e2c66710534c07af9065b668263eb58d5fa79941) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ac4b8ed7ced59e7a215e34ed4068fd9ca0bec85a) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the original massless law at even side at least two, spacing $a>0$, and $\beta\ge0$. At $k$ ordered positions take bounded Borel, possibly link-dependent tests $f_i$ satisfying $a^2\|f_i\|_2\le1$ at every field. Use the literal smeared rows $a^2\sqrt a\, f_i$. Write $Z_0$ for the original massless denominator.

For even $k$ the maximum of the modulus of the normalized complex integral equals the maximum of the normalized integral of the absolute value. On any link event $E$, both equal

$$
 \frac{a^{k/2}}{Z_0}
 \int_E \mathrm{gaugeDensity}(\beta,U)
 \prod_{\substack{k<i\le N\\\mathrm{Gram\ modes}}}
 \sqrt[4]{\lambda_i(U)}\,dU .
$$

Here $dU$ is product Haar and the $N$ Gram eigenvalues are in increasing order with multiplicity, numbered from one. The product is extended by zero for $k>N$. A single test family realizes the nonnegative real value simultaneously on all events. On the full field space this is the original U1 source functional.

## Attainment

[Select](Select.lean) proves measurable selection for a closed constraint with compact metric fibre and Borel input. Hitting a closed ball is Borel by compact projection. Successive measurable choices from a countable dense sequence have geometrically summable displacements. Their pointwise limit is measurable and satisfies the exact constraint.

[Realize](Realize.lean) applies this to a compact coordinate ball containing all admissible unit rows. The row norms, projection constraints and target complex word are continuous in the finite input entries. The entries themselves only need to be measurable in the link field.

[Full](Full.lean) changes one row by a unit phase when the degree is positive. At degree zero the original Pfaffian orientation fixes the sign. Thus the [pointwise maximum](../MaximumWord/README.md) gives the required nonempty fibres, without choosing a measurable eigenbasis.

[Path](Path.lean) restores the spacing powers and [All](All.lean) proves the two maximum statements, including their common attainment. The maximizing tests may depend on the whole link field. This does not prove a bound uniform in the cutoff or identify the maximizer with a fixed continuum test. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MeasurableMaximum
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,085 upstream and 5 local modules use 128 library imports. Replay counted 21,881 constants, 8,648 named roots including 47 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `aeb8e0f24fa524f38441f1dddfe358fa32b0cb3b28baf4314be917b372e65eb0`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
