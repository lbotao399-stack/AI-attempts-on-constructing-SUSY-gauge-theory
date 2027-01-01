# Termwise integration of the generated ratio family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/34d75c92405104c25749c9ec5b22a9c95564488f) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/29c76019123d51ed2389174d115ef0de128c9411) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The [finite generated component](../GeneratedRatios/README.md) and [absolute series](../MayerSeries/README.md) use the same principal covariance. [Actual](Actual.lean) now gives the [complex comparison band](Band.lean) with the actual owner, Wick, rare-event and score factors.

## Checked calculation

For each live coordinate injection, [Payload](Payload.lean) keeps the physical payload with the empty ratio family. Multiplying this base by the product of the selected Mayer factors gives exactly the finite injected payload. Summing over the finite selections restores the full exponential at these endpoints.

Let $K$ be the original covariance ceiling and $K_c=yK$ the ceiling for the real comparison at complex parameter $\beta$. The bound for the total square-root price uses $K$. [Cost](Cost.lean) and [Sum](Sum.lean) use $K_c$ for each selected factor. For a finite selection $Y$, write $F_Y$ for the signed payload times the original normalized density. For $w\ge0$ the summed estimate is

$$
\sum_{\substack{Y\\\mathrm{finite\ selections}}}w^{|Y|}
\int |F_Y(z)|\,dz
\le \texttt{cost}\,
\exp\!\left(w e^{2+8K_c}
\sum_{\substack{\gamma\\\mathrm{ratio\ labels}}}\sqrt{|\mathrm{coeff}_\gamma|}\right).
$$

The cost retains the owner product, scalar and path rows, simultaneous rare-event tail, polynomial score moment and complex modulus. [Integral](Integral.lean) gives integrability, signed exchange and regrouping by any fixed selection key.

For $N$ active and $n$ selected coordinates, [Modulus](Modulus.lean) and [Transfer](Transfer.lean) give the exact multiplier for absolute integration on the larger space,

$$
\frac{(|\beta|/\Re\beta)^{N/2}}{(|\beta|/\Re\beta)^{n/2}}.
$$

At $\beta=g^{-2}$ it is one. [Live](Live.lean) controls the sum of norms of the full signed integrals by the marginal estimate without the extra multiplier.

## Scope

[Series](History.lean) requires the primitive owner and path data, geometry, score and mask fixed across the ratio selections. Positive owner coefficient is needed for strict suppression. There is no realization of those data over the interacting history, no bound for arbitrary changing payloads and no volume-uniform connected-gas or derivative theorem. The next step is to replace the volume cost by a prescribed-site sum for all ratio labels whose full coordinate neighborhoods hit that site. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/GeneratedSeries
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,177 upstream and 12 local modules use 101 library imports. Replay counted 10,316 constants, 4,793 named roots including 27 local, and 47 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d48078c4724f2251692891e3fa736f5b737f8a198d0b40976332a1e0a5a9b027`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
