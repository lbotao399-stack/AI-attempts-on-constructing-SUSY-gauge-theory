# Vacuum probabilities and the opposite-Weyl low tail

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9162f78b71ccdc4c30f03548eb4293c6d4680735) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/edd963c0577e758fc52b1957be062f0923f856a9) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use even sides at least two, $\beta\ge0$, spacing $a>0$, and the [opposite-Weyl tests](../WeylMaximum/README.md) in both windows $\sigma\le t$. At each field $\sigma$ denotes the least singular value of the overlap. Probabilities and expectations below use the original normalized massless vacuum under product Haar. Its density vanishes at $\sigma=0$.

[Stages](Stages.lean) writes the attained maximum of the signed modulus as

$$
 a\,\mathbb E\!\left[\mathbf1_{0<\sigma\le t}\,
 \frac{\sqrt{1-\sigma^2}}{\sigma}\right].
$$

Replacing the numerator of the fraction by one gives the truncated inverse moment $a\,\mathbb E[\mathbf1_{0<\sigma\le t}/\sigma]$. The increase is between zero and $a$, since at positive $\sigma$ the difference of the two fractions is $\sigma/(1+\sqrt{1-\sigma^2})\le\sigma\le1$.

## A criterion involving only vacuum probabilities

For $t>0$ put $F(t)=\mathbb P(\sigma\le t)$. [Dyadic](Dyadic.lean) and [Limit](Limit.lean) give

$$
 a\,\mathbb E\!\left[\frac{\mathbf1_{0<\sigma\le t}}{\sigma}\right]
 \le \sup_{m\in\mathbb N}
 a\left(\frac{F(t)}{t}
 +\sum_{\substack{0\le i<m\\\mathrm{dyadic\ levels}}}
 \frac{F(t/2^i)}{t/2^i}\right)
 \le 2a\,\mathbb E\!\left[\frac{\mathbf1_{0<\sigma\le t}}{\sigma}\right].
$$

The first term outside the sum is intentional. At each level the difference of twice the current probability divided by its cutoff and the next probability divided by its cutoff charges exactly the half-open shell $(t/2,t]$ at the current scale. The remaining inverse moment tends to zero at each fixed lattice by dominated convergence, using the integrable two-row maximum and the massless vacuum.

For any sequence of actual U1 regulators with spacing tending to zero and any positive sequence of thresholds, the following are equivalent.

1. Every sequence of admissible link-dependent opposite-Weyl test pairs has vanishing original U1 source functional in modulus.
2. Every such sequence has vanishing normalized absolute variation resolved at both independent heights.
3. The displayed truncated inverse moment tends to zero.
4. The displayed finite probability sums, including their boundary term and spacing factor, tend to zero uniformly in their length.

This includes thresholds given by spacing times a shrinking physical cutoff. Necessity uses measurable maximizers separately at every stage. The equivalence does not assert the probability estimate on the interacting trajectory, or necessity for a smaller class of prescribed continuum tests. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WeylTail
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,100 upstream and 3 local modules use 128 library imports. Replay counted 23,185 constants, 8,844 named roots including 48 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `0c8ddf2a0ccdda210bfd51cdc449c4c2d0c5bf74af84f2def836aa0257cc9ed8`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
