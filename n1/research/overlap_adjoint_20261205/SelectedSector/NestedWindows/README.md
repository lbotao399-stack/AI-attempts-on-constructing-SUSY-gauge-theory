# Sharp massless source maxima under nested spectral cutoffs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3c1ae1bf9f407e7c705c50dc5920f75571324c7f) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1b2fbb0ceebbb8f35d7e33d2c17d2448592d747a) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). At even side at least two, take the original massless law with $\beta\ge0$ and spacing $a>0$. Use the [bounded Borel tests](../MeasurableMaximum/README.md) with $a^2\|f_i\|_2\le1$ at each field. At ordered position $i$, restrict the row to singular values at most $b_i$, where $b_1\le\cdots\le b_k$. Count singular values with multiplicity. Write $Z_0$ for the massless denominator.

For even $k$, on every link event $E$, the largest absolute value of the normalized integral and the largest normalized integral of the absolute value are both

$$
 \frac{a^{k/2}}{Z_0}
 \int_{E\cap\{U\mid \forall i\in\{1,\ldots,k\},\ \sigma_i(U)\le b_i\}}
 \mathrm{gaugeDensity}(\beta,U)
 \prod_{\substack{k<i\le N\\\mathrm{singular\ modes}}}
 \sqrt{\sigma_i(U)}\,dU .
$$

Here $dU$ is product Haar and $\sigma_1\le\cdots\le\sigma_N$ are the ordered singular values of the overlap. The rank condition means that at least $i$ singular values lie below or at $b_i$ for each $i$. For $k>N$ the event is empty. The same Borel family attains both values with nonnegative real integrand.

[Ordered](Ordered.lean) proves necessity by extracting distinct allowed modes from a nonzero alternating word. For sufficiency, the first $k$ eigenrows in increasing order meet every cutoff and attain the unrestricted maximum.

[Prefix](Prefix.lean) reads each rank from the trace of a Borel projection. Measurable selection then gives the integrated maximum. In particular restricting just the first $j\le k$ positions to a common threshold $t\le1$ restricts the integral to fields with at least $j$ singular values at most $t$.

[Zero](Zero.lean) takes all $2j$ thresholds equal to zero. Only nullity $2j$ contributes. The sharp value on all fields is $a^j R_j/Z_0$, with $R_j$ the [integrated leading Pfaffian coefficient on this stratum](../KernelOrder/README.md). This identity does not estimate its cutoff dependence. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/NestedWindows
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,090 upstream and 3 local modules use 128 library imports. Replay counted 22,132 constants, 8,685 named roots including 37 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `a07fc3cf10e234f1e339fac0a4e4acb8b3839f260a78a73d80d9b114a2ef4142`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
