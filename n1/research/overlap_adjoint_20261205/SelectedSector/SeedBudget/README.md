# Compulsory seed costs on the original tree slice

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bef93d28f90b71104e759601ffe97806e3992f0a) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c81d3d28d1ef603d7f72a3a25a34d5a5eb67badf) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The scale comparisons use [§7.2, pp. 38–39](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The physical energy inputs come from the regions of Lemma 10.3 and Corollary 10.4.

## Count and payment

The disjoint sum of fine, noise and actual output flag labels has cardinality \(m=|S_f|+|S_n|+|\operatorname{Bad}(V)|\), including labels with identical projections. Its incident sites recover the original tree-slice locations. Each seed has at most four sites. The native maximum distance on the periodic lattice gives \((2R+1)^4\) as an upper bound at real radius \(R\ge0\). In a component with \(m_0\) seeds the 500-radius halo union therefore has at most \(4(1000r+1)^4m_0\) sites. Frozen links, paired logarithms and H1 keys cost respectively \(4L^4,8L^4,9\) slots per site. Both endpoints remain available. A suppressed coverage test keeps its physical query.

The current and flat positive matrices share the prescribed spectral interval. Pairing the local three-colour traces with sign one half times flat minus current bounds their real part by \(3(\log M-\log\mu)/2\) on \([\mu,M]\). The complex chart constant with Haar density \(j>0\) contributes
$$
 \left|j(2\pi/\beta)^{3/2}\right|^{-1}
 \le \frac{1}{j}\left(\frac{D}{2\pi}\right)^{3/2}g^{-3},
 \qquad |\beta g^2|\le D.
$$
For fixed retained keys the product of frame and conditional bond densities has uniform-reference average one. The conditional bond probabilities may depend on every chosen frame. This calculation preserves zero likelihoods.

The six raw rows and the selected negative affine squares are partitioned by site. The square already includes the channel weight. An outer per-site lower bound with loss \(w_h A r^2(t^3+t e^{-\sigma r})\) gives total loss at most \(4 A\,1001^4 r^6(t^3+t e^{-\sigma r})m_0\) for \(r\ge1\). The local inner input is \(2ct^2\) per typed seed on each original inner component in each channel. For fixed comparisons, positive \(c,\sigma\), fixed stage constants and a sufficiently small comparison coupling, the outer loss consumes at most \(ct^2m_0\). The ancillary logarithm consumes at most \(\operatorname{Re}\beta\,ct^2m_0/2\). The choice is independent of sample and period.

## Result and scope

With \(\delta\le\operatorname{Re}(\beta g^2)\), the theorem in [Actual](Actual.lean) proves
$$
 |B_{\rm total}|\le\exp\!\left(-\frac{\delta c}{2}(t/g)^2m\right).
$$
[Uniform](Uniform.lean) supplies the common delay. [Numerics](Numerics.lean) derives the three generated counts, the reserve and the combined absorption. [Complete](Complete.lean) also gives the value bound with profiles replaced by one at supported samples. Taking a logarithm of a vanishing likelihood would lose that branch. The proof multiplies those densities directly.

The hypotheses retain the normalized weights and selected stencil reach. On nonzero total support one needs the actual matrix and tag representation in [ReadAt](Physical.lean), the inner bound, the weighted per-site outer estimate and unit profiles. Identification with all physical fields, row registrations, predictor outcomes, support-to-energy implications, moving derivatives and the integrated hierarchy remain open. This conditional estimate changes no U1 grade.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SeedBudget
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,430 upstream and 32 local modules use 101 library imports. Replay counted 12,089 constants, 5,710 named roots including 129 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d23c47799291d77099656ed06ac623d4403e9e69f379c618b3f4e6d3978328c6`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
