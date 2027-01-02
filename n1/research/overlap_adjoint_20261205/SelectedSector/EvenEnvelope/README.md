# A necessary and sufficient capped-law criterion for physical mixed words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9aff7975070f10b9a22a3c6ad529d2e72c058025) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/912aac58c3e51939b94158bb2049a2140a53814d) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). On every actual U1 regulator let $0<a\le1$ be the spacing and let $k\ge2$ be even. Keep the same $k$ along the sequence. Then the following three bounds are equivalent.

1. The normalized signed massless source functional is uniformly bounded for all even degrees through $k$ and all bounded Borel smeared gluino tests with $a^2\|f_i\|_2\le1$. The rows may depend on all links.
2. For all original bounded Borel requests with at most $k$ smeared gluino rows and arbitrarily many massless equation rows, the modulus is bounded by a common constant times the product of the row bounds. The bounds are on $a^2\|f_i\|_2$ for a gluino and $a\sqrt a\|f_i\|_2$ for an equation row.
3. For one $0<\theta\le1$ the [capped law](../CappedModes/README.md) at scale $\sqrt a$ and degree $k$ assigns probability at least $\theta$ to the event that every overlap singular value is at least $\theta^2a$, at every stage.

## Necessity

[Events](Events.lean) proves even rank for every spectral subset of the Gram operator on gauge support. The independent sign on that subset has determinant one by charge orientation. Thus the number of singular values strictly below $a$ is even, including when there are zero modes.

The cap selects the smaller of that number and $k$. Consequently the maximum in the capped density can be taken over even degrees only. On any link event the capped mass divided by the original massless partition lies between each of the [attained degree maxima](../MeasurableMaximum/README.md) and their sum over even degrees through $k$. No exchange of integration and maximization is needed.

[Uniform](Uniform.lean) applies this to the full space. A bound $C$ in the first assertion gives a capped mass ratio at most $(k/2+1)C$, since there are $k/2+1$ even degrees including the vacuum. The earlier capped criterion gives the third assertion. Conversely the third assertion gives the second with constant $1/(\theta^{k+1})$. Restriction gives the first.

This characterizes the uniform estimate for the specified adaptive tests. A common probability margin for the actual trajectory and the all-scale generated source bounds remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/EvenEnvelope
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,103 upstream and 2 local modules use 128 library imports. Replay counted 23,310 constants, 8,878 named roots including 34 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `5fbaa61961f676271e32ce9972a94dec649339a5eead43be108aed2d86bae2fc`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
