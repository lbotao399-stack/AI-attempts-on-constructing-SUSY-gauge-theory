# Minimizing frames and the raw predictor comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1de00b5a00b1468a8e4d0a4994e25df11a3d1f45) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d6155d488bc797e97047c883436a99de85e4b568) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For (10.2), pp. 112–113, let $X$ be samples with nonnegative unit weights $w$, let $q$ minimize the weighted squared chord, and write $A$ for the mean of their unit quaternions. [Radial](Radial.lean) proves the exact identity

$$
 \|\mathrm{qvec}(q)-A\|=\tfrac12\sum_k w_k r(qX_k^{-1})^2.
$$

It holds also for $A=0$. Apply it to the [frozen row](Row.lean), including the previous diagonal endpoint. Comparing with the constant frame gives the [common mean bound](Center.lean). For $p_0$ sites, compare the actual global minimizer $h$ to an arbitrary array $g$ of rotations on lifted labels. [Change](Change.lean) and [Pivot](Pivot.lean) give a single $c$ with

$$
 p_0 \sum_x r(h_x(cg_x)^{-1})
 \le 4 \sum_{x,x',o} w_o r(g_x W_{xx',o} g_{x'}^{-1}).
$$

This requires identity diagonal pairs and inversion under a weight-preserving reversal. [Site](Site.lean) uses the original successful raw frame test and paired paths. The array $g$ may distinguish labels with coincident periodic projections.

For $0<\delta_Q\le1$, [Bond](Bond.lean) uses the exact minimum on success and bounds every sampled outcome on failure. [Connector](Connector.lean) keeps both endpoint errors and the intervening straight transport on the same sample. [Output](Output.lean) bounds the actual coarse plaquette chord by the sum of its four noise chords plus $2/\delta_Q$ times the sum of the four weighted connector mismatches against the common rotations. Repeated physical boundary labels retain their multiplicities.

The bound still needs the geometric fine plaquette estimates of (10.3)–(10.5). It does not establish (12.9), a continuum theorem or a grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/FrameComparison
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,844 upstream and 12 local modules use 128 library imports. Replay counted 15,994 constants, 7,222 named roots including 47 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `3cd573f191000c9c9069008b1cc5235895a4df071d1addc3929e02926db5eb7d`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
