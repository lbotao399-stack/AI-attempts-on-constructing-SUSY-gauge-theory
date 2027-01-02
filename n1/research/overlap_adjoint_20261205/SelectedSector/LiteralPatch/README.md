# Centered T0 geometry, gauge covariance and tree integration

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a91472441659634060443f6a78ac6cefd9d71fec) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ed8712e88b068f99b5642ca9b203856123247232) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Geometry](Geometry.lean) takes the numerical table of November §§7.1 and 11.1 with patch radius $(J+3)L$ and side $(2J+6)L+1$. It retains all lifted internal edges and sorted faces, all axial choices and the ordered draw multiplicities on distinct lifted bond positions. Periodic coincidences do not collapse labels. [Reverse](Reverse.lean), [Endpoints](Endpoints.lean) and [Paired](Paired.lean) identify the signed lists, all their endpoints and the straight coarse translation.

For $N=LM$ with positive sides, $1/2-20\delta_F^2>0$ and $\delta_Q\le1$, [Tests](Tests.lean) and [Mean](Mean.lean) transport the actual site test and both branches of the bond rule. At fixed tags the likelihoods and joint weight are unchanged. The [predictor](Predictor.lean) transforms at both ends. Writing $g'$ for the restriction of the fine transformation $g$ to the stored coarse centers, the [law](Literal.lean) obeys

$$
P(gU,g'V)=P(U,V).
$$

[Center](Center.lean) identifies those centers with the tree roots. [Step](Step.lean) supplies the forward transition assuming $\beta\kappa\ge0$ and an eligible axial label at each failed site. For odd $L$, [Original](Original.lean) evaluates its action at each fixed $V$ on the actual ordered signed word and vacuum. Each assignment of internal orders gives the same integral. [Average](Average.lean) uses independent uniform assignments. Arbitrary bounded Borel rows retain the eliminated variables through restoration and rotation. Covariant rows and the scalar vacuum need only the retained links. [Inheritance](Inheritance.lean) preserves invariance at the first roots under a further composition.

The parameters for order and frame coordinates supply no analytic solution. This package leaves eligibility, analytic frame estimates, full signed-coordinate symmetry, the generated regular and forced expansions and (12.9) open. No continuum or score conclusion follows.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/LiteralPatch
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,807 upstream and 20 local modules use 128 library imports. Replay counted 15,791 constants, 7,107 named roots including 63 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `28b2d3ea5e6cb2460c7503a4f79e746aa9d9f340c4812f8848730af11d37ad58`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
