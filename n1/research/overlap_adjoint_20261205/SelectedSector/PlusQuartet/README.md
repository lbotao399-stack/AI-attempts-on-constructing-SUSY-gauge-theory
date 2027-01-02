# The plus-four index and separated chiral pairs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap D01.2 and U1.U13, U1.U17.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1ef01346fb38ed22324569839670e5f864face8c) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c989bb0854fa2650550de37f3de995a9485fb1f9) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the original four-antiperiodic, massless regulator at even side $n\ge2$ and $\beta\ge0$, consider the [centered chiral pairs](../ChiralQuartet/README.md). The index is the positive chiral kernel dimension minus the negative one. The result concerns the bare adjoint index.

## Which fields contribute

At a configuration of nonzero gauge density write $P$ for the orthogonal overlap kernel projector. A label $i$ is a site and a color. The final digit in a matrix label is a spin. Write $d_i=P^{i0}{}_{i0}$ and
$$
M_{ij}=|P^{i0}{}_{j0}|^2+|P^{i0}{}_{j1}|^2,
\qquad K_{ij}=d_i d_j-M_{ij}.
$$
The $M_{ij}$ and the $K_{ij}$ are symmetric and nonnegative. [Count](Count.lean) uses the grading and the paired spin rows to obtain
$$
\sum_{j\,\text{site and color}} M_{ij}=d_i,
\qquad
2\sum_{i\,\text{site and color}} d_i=\dim_{\mathbb C}\ker D_+ .
$$
Here $\ker D_+$ denotes the positive part of $\ker D$. At nullity four the possible pairs of index and diagonal sum are $(-4,0),(0,1),(4,2)$. The row sum of $K$ is $d_i$ times the diagonal sum minus $d_i$. Thus the first two cases have identically zero $K$.

Let $W$ be the gauge density times the quadratic mass coefficient of the Pfaffian restricted to nullity four and index $+4$, extended by zero. [Sum](Sum.lean) proves that the centered, gauge-weighted pair at distinct labels is $W K_{ij}$. Extend this off-diagonal table by zero at equal labels. Its row sum is $W d_i$ and its total is $2W$. A strictly positive entry exists exactly on the positive-gauge part of this layer. The zero extension discards the repeated-label contact. A pair of distinct colors can still be at one physical site.

## Separated sites

Suppose $W>0$. Multiplying two spin blocks with first rows $(u,v)$ and $(s,t)$ gives first row $(us-v\bar t,ut+v\bar s)$. Its squared length is $(|u|^2+|v|^2)(|s|^2+|t|^2)$. Thus $P^2=P$ and Cauchy–Schwarz give [Comparison](Comparison.lean)
$$
\begin{aligned}
M_{ij}
&\le\left(\sum_{k\,\text{site and color}}\sqrt{M_{ik}M_{kj}}\right)^2
\le 2\sum_{k\,\text{site and color}}\frac{M_{ik}M_{kj}}{d_k}
=2\sum_{k\,\text{site and color}}\frac{K_{ik}K_{kj}}{d_k}.
\end{aligned}
$$
Zero rows contribute zero. To see the last equality, expand both factors in $K$. The three additional terms sum to $2d_i d_j-d_i d_j-d_i d_j=0$.

For nonnegative costs $f_{ij}\le g_{ij}$ and $f_{ij}\le g_{ik}+g_{kj}$ for every intermediate label $k$, multiply the preceding inequality by $f_{ij}$ and sum. Each of the two costs on the right collapses against one marginal of $K$. As $d_i d_j=K_{ij}+M_{ij}$, the coefficient is $1+2(1+1)=5$. The [weighted conclusion](Tail.lean) holds also where $W=0$.

For any distance on sites, ignoring color, and $h>0$, take the two thresholds $2h,h$. Sums run over ordered site-color pairs.
$$
\sum_{\substack{i,j\,\text{site and color}\\ \operatorname{dist}(i,j)\ge 2h}} W d_i d_j
\le 5\sum_{\substack{i,j\,\text{site and color}\\ \operatorname{dist}(i,j)\ge h}} W K_{ij}
\le 5\sum_{\substack{i,j\,\text{site and color}\\ \operatorname{dist}(i,j)\ge h}} W d_i d_j.
$$
This compares concentration at a fixed regulator. A whole-box lower bound could come from pairs escaping every fixed physical window as the period grows. U17 needs a bound on a fixed separated test through the physical limits. No such bound, magnetic comparison or grade change is claimed here.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PlusQuartet
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,255 upstream and 4 local modules use 130 library imports. Replay counted 26,098 constants, 9,771 named roots including 54 local, and 65 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `cdaa97393256572873687b33c72a40a2b8dfb48dbae828380642cc7badb116cd`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
