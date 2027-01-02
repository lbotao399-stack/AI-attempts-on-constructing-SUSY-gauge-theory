# A spectral criterion for the massless comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ef76629d72ee2c83eb057967857f12945f8ef054) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/410e7500bc85fc5df2f0ebc698f6d173d0ceddc0) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). At even $n\ge2$ take $\beta\ge0$ and lattice spacing $0<a\le1$. For each $D$ let $w_i$ be the fourth roots of the eigenvalues of $D^\dagger D$ with multiplicities. Use [ModeProduct](../ModeProduct/README.md) for the product of the largest $N-j$ weights, extended by zero for $j>N$.

## At most $k$ replacements

[Cut](Cut.lean) takes the maximum of these products times $r^j$ over $0\le j\le k$, where $r=\sqrt a$. For $k\le N$ this replaces each of the $k$ smallest $w_i$ by $\max(r,w_i)$ and leaves every other factor unchanged. The result is independent of ties. It is positive precisely when the nullity is at most $k$. If there are at most $k$ weights below $r$, the result equals the fully clipped product.

Multiply this maximum by the original gauge density. Let $M$ be its integral under product Haar and let $P$ be the probability under this normalized weight that every $w_i\ge\theta r$. This event means that the smallest singular value of $D$ is at least $\theta^2 a$. Both quantities depend on the regulator and $k$. With $0<\theta\le1$ and $k\ge1$, [Ratios](Ratios.lean) and [Probability](Probability.lean) give

$$
0<Z_0\le M,\qquad P\theta^k\le\frac{Z_0}{M}\le\theta+(1-\theta)P .
$$

The gauge integral of the original massless vacuum is $Z_0$. On the event, every proposed replacement costs at most $\theta^{-1}$. On its complement, the one-mode replacement already gives the upper bound $\theta$ for the ratio of weights wherever the new weight is positive. The proofs multiply before integrating and never divide by a fieldwise vacuum.

[Stages](Stages.lean) proves the equivalence for one fixed $k\ge1$ along the actual family. A common bound $M\le C Z_0$ with $C\ge1$ implies $P\ge\theta$ at $\theta=1/(2C)$ throughout the family. Conversely a common $P\ge\delta>0$ at any fixed $\theta$ as above gives $M/Z_0\le1/(\delta\theta^k)$.

## Physical requests

[Comparison](Comparison.lean) gives $M$ at most the [balanced mass sum](../BalancedMass/README.md) at $m=a$ through power $\lfloor(k+3)/2\rfloor$. At any placement of at most $k$ smeared gluino rows and any number of equation rows use the same bounded Borel requests and row bounds $B_i$ as there. The absolute integral of the original undivided massless word with gauge density is at most

$$
M\prod_{i\in\mathrm{source\ positions}} B_i .
$$

For a gauge event restrict $M$ to the same event. For a measurable forcing event under the finite path law with height at least $t$, the normalized absolute integral including the path density is bounded by $e^{-t}/(\delta\theta^k)$ times the row product under the stated probability margin. No common margin, full RG comparison or (12.9) is proved. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/CappedModes
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,039 upstream and 5 local modules use 128 library imports. Replay counted 20,074 constants, 8,180 named roots including 48 local, and 54 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `b3164454a62a917b060c5b834ade028408560c442af192136bb287719767a9b3`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
