# Centered internal trees and the original Haar slice

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/81b3c918e20e71a3510cd76832be31f58772a7c1) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e0801d16e63d0339ddecba31099ee78fc9e92e4d) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the tree step in November §§7.1 and 11.1, fix an arbitrary axis order at each physical coarse site. [Route](Route.lean) uses the exact signed centered displacement. Every prefix is the chosen route to its endpoint in the same cell, including a crossing of the fine torus seam. The [forest](Forest.lean) supplies the original [axial path input](../AxialCopies/Tree.lean) at depth at most $4l$. The stored positive link on a reversed step starts at its predecessor. Each eliminated link corresponds to exactly one nonroot. [Count](Count.lean) gives $|\mathrm{edges}|+|\mathrm{Site}(m)|=|\mathrm{Site}(lm)|$ for every positive odd block length and positive coarse period.

[Frame](Frame.lean) uses the physical link word from the root. It depends only on the eliminated links. It is the [unique](Unique.lean) root-preserving transformation sending the entire tree to one. Its reduction retracts onto the slice and is unchanged by root-preserving gauge transformations.

[Condition](Condition.lean) proves preservation of the retained product Haar measure for each fixed tree array. [Slice](Slice.lean) proves the joint law of the original tree coordinates and transformed retained links under the actual U01 link measure. It is exactly their product. [Observable](Observable.lean) gives the pushforward identity for every measurable root-invariant reading. [Integral](Integral.lean) gives both equality of the signed integrals and equivalence of integrability for complex readings. This equivalence alone does not prove integrability.

The tree is fixed here. The actual weighted observables must still be shown invariant. Independent orders, their symmetry, tag averaging and the full generated step are separate questions.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/TreePaths
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,633 upstream and 19 local modules use 101 library imports. Replay counted 13,802 constants, 6,349 named roots including 82 local, and 50 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `61059622aadaf455abfe1b56a931a417e5c35f39db65150a7c7f3b6c60807703`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
