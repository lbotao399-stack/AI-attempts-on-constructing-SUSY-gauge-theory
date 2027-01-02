# Axial comparison on the lifted T0 box and unconditional availability of fallback labels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/80c51d07dc3dee97bc37a82f97f84aa47524dc79) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8975fa3cabcca00ad9021fde2fefb654b639336b) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the fallback of §7.1 use (10.1), pp. 111–112. Write $p$ for the number of sites on a side of the lifted box and $H^a$ for its axial transport in identity order from $a$. For any common left rotation $g_a$ at each candidate, [Estimate](Estimate.lean) proves

$$
\sum_{a\in D}\sum_{e\subset D}
 r\bigl(g_a H^a_{e_-} U_e (g_a H^a_{e_+})^{-1}\bigr)
\le |D| p \sum_{f\subset D}r(U_f).
$$

[Align](Align.lean) treats forward extension and backward cancellation on the last active axis. [Clip](Clip.lean) replaces the unused coordinates of each root by those of the endpoint. The [plaquette estimate](Square.lean) bounds the change of transverse displacement by one chord. [Slice](Slice.lean) telescopes to the reference slice, and [Swap](Swap.lean) counts the reference terms and line costs by involutions. There are six [sorted pairs](Directions.lean). [Edges](Edges.lean) and [Faces](Faces.lean) preserve exactly the lifted multiplicities, including periodic coincidences.

At a numerical coarse site take $p=2(J+3)L+1$ and $g_a=(H^a_{Ly})^{-1}$. For $Cn\ge p$, [Supply](Supply.lean) obtains an eligible label $(a,1)$ for every real field and every site. This proves nonemptiness. The original conditional sample remains uniform over **all** eligible labels. [Kernel](Kernel.lean) discharges the cover hypothesis from the normalized transition at positive sides, $\delta_Q\le1$, $1/2-20\delta_F^2>0$ and $\beta\kappa\ge0$. For odd $L$, [Original](Original.lean) specializes the random tree and vacuum integrations to the same transition with the undivided bounded Borel rows.

The comparison uses one order and makes no claim of optimality. The moving reverse integral and the generated regular and forced estimates of (12.9) remain open. No continuum or grade conclusion follows.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/AxialSupply
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,827 upstream and 17 local modules use 128 library imports. Replay counted 15,924 constants, 7,175 named roots including 68 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `1bf92c4a2e63827fe6b33a2144c62551a3fab70a3f91c2b9964fbea8d4517c01`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
