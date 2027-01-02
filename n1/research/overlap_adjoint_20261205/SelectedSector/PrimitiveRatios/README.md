# Physical link locality for the original Gaussian ratios

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2a0aa1bf4901c67ad67eb2e94a54e2dfe591bec5) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4735d2c0aba347195ff1f318572cf021c515fa79) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For a [ratio label](../RatioSupport/Labels.lean) take the union of the radius $20r$ balls about the projections of its two endpoints and every ordered intermediate read, or the single endpoint for a linear label. Use the same geometry, lifted kernels, injection and admission parameters on both slices. The [comparison](Fields.lean) asks for

- seed membership on this union,
- the coarse link value when both endpoints lie inside,
- the fine link value and tree membership when both projected endpoints lie inside.

## Radius calculation

Use $r\ge 5$, $r\ge\mathrm{cut}$, $r\ge\mathrm{inspect}(\delta,\sigma)$, $r\ge 2(M+1)+B$ and $r\ge r_0$. Around each [inner read](../LocalRatios/README.md) the remaining $5r$ includes the last link step. Moving to an incident row costs at most $r$. The two nested source reads satisfy

$$
2\,\mathrm{cut}+\mathrm{inspect}(\delta,\sigma)+4\le3r+4\le4r-1.
$$

[Selector](Selector.lean) handles every plaquette outside the inspection radius by the group diameter bound, including equality. The remaining tests use the local field. [Transport](Transport.lean), [Prediction](Prediction.lean) and [Copies](Copies.lean) recover the ordered transports, both predictor frames, connector and right derivative. [Incident](Incident.lean) proves equality of the full affine rows. [Realize](Realize.lean) adds the offsets and gives equality of the exact ratio coefficient, square-root price, exponent and every entry of the endpoint covariance rows. Sampling policies, channels and active masks may differ under admission.

[Actual](Actual.lean) gives this conclusion and the [order-zero site estimate](../RatioSupport/Band.lean) on the same first tagged slice under the displayed chart, sector, margin and cost hypotheses. The estimate applies at $H=20$. The second slice needs only the stated admission and local agreement.

Seed and tree decisions remain inputs. Differentiated summation and realization across histories remain open. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PrimitiveRatios
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,225 upstream and 15 local modules use 101 library imports. Replay counted 10,615 constants, 4,952 named roots including 40 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `767c9f8bc8eb1f465c6c882e8c4565773f7cfc6eeec79f4430882e07d21a2341`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
