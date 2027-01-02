# Ordered path prices and both lifted frame comparisons

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dc6975de2a6f14eb370a0ff0d9a9bdbc40809fe7) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9e6f6d7991e48f2fdb3bd73ea0834eaf54f346f9) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the comparison leading to (10.3), pp. 112–113, let $p$ be the lifted side length, $D$ the box and $g$ an arbitrary rotation at each lifted label. Write $E(g)$ for the sum of positive interior edge chords dressed by $g$, and $F$ for the sorted interior plaquette chord sum. For every coordinate order $\sigma$, [Count](Count.lean) proves

$$
\sum_{x,x'\in D} r(g_x U(\gamma^\sigma_{xx'})g_{x'}^{-1}) \le |D|p E(g).
$$

[Ordered](Ordered.lean) checks signed extension and cancellation. [Sweep](Sweep.lean) telescopes along the active line, [Exchange](Exchange.lean) counts complementary coordinates and [Average](Average.lean) keeps the order law normalized. The multiplicity is for the full-line upper bound. [NativeEdges](NativeEdges.lean) identifies the original positive lifted edge sum.

A single rotation aligns the selected T0 frame $h$ at a given site with $g$. The [successful](Success.lean) and [failed](Failure.lean) cases respectively give

$$
\sum_{x\in D}r(h_x(cg_x)^{-1})\le 4pE(g),
\qquad
\sum_{x\in D}r(h_x(cg_x)^{-1})\le p(Cn\,F+E(g)).
$$

The second uses the selected eligible label. [Selected](Selected.lean) uses nonzero joint weight or an explicitly required site key in a nonzero partial likelihood product. With positive sides, $Cn\ge0$ and $1/2-20\delta_F^2>0$, the single-patch joint-support corollary gives $E(g)\le pF$ and alignment at most $p(Cn+4p)F$.

A simultaneous comparison for the four sites in one larger box, (10.4)–(10.6), the estimates of (12.9), the continuum theorem and grading remain separate.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PatchPaths
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,856 upstream and 14 local modules use 128 library imports. Replay counted 16,128 constants, 7,259 named roots including 37 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `9000e065afc619b173bb4ca009d976ac78ba033a2158cc6d95e952d73ac73f85`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
