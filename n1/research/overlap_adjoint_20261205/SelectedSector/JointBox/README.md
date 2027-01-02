# The lifted four-corner comparison and (10.5) for the physical predictor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9140987d9580827be6ba991200025054e8427a85) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7faa52f86c9a5a18eee529efac8424867eba9c36) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use §7.1 and pp. 112–113. The T0 patch has side $p=2(J+3)L+1$. Take $P=p+2L$ for the box containing the four positively shifted patches and write $F$ for its sorted lifted plaquette chord sum. [Residue](Residue.lean) injects the decoder fiber into a residue fiber with $L^{4(J-1)}$ elements. Thus $L^4 w\le1$ when $J\ge1$. [Lines](Lines.lean) counts each straight layer by its injective lifted starts.

Take a single comparison gauge with total link displacement at most $PF$. [Align](Align.lean) and [Charge](Charge.lean) give the (10.3) and (10.4) estimates. For the chosen corner rotations, the summed site mismatch is bounded by $p(Cn+4P)F$, and the weighted connector mismatch by

$$
 [2p(Cn+4P)+LP]F/L^4.
$$

[Match](Match.lean) checks that both ordered routes embed the opposite patch identically. [Around](Around.lean) uses the same rotation there on both paths. The individual rotations belong to lifted corners even if periodic projection coincides. All site and bond decisions are those of the same physical tuple.

Take positive $M,L,J$, fine side $LM$, $0<\delta_Q\le 1$, $1/2-20\delta_F^2>0$, $K\ge0$ and $0\le Cn\le Kp$. Put

$$
 C=\frac{8}{\delta_Q}\bigl[2(2J+7)(K(2J+7)+4(2J+9))+(2J+9)\bigr].
$$

[Output](Output.lean) proves both inequalities of (10.5) at each coarse plaquette $q$ for the actual shared predictor $Q$ and coarse field $V$,

$$
 r(Q_q)\le C L^{-2} F,\qquad
 r(V_q)\le \sum_{e\in\partial q}r(V_e Q_e^{-1})+C L^{-2} F.
$$

The sum counts all four positive-key boundary occurrences. Nonzero joint weight suffices. For a nonzero partial reverse product the four site keys must be listed, with no extra bond key needed. The comparison is uniform in $L$ at fixed $K,J,\delta_Q$. Nonemptiness of the full site law is obtained separately for $Cn\ge p$ in [AxialSupply](../AxialSupply/README.md).

This package leaves global reuse, (10.6) and the integrated hierarchy of (12.9) open. No grade or continuum conclusion follows.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/JointBox
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,870 upstream and 19 local modules use 128 library imports. Replay counted 16,460 constants, 7,329 named roots including 70 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `194ec4301a4c56b2946c97314e332a23b500325333ef9ef2c5d5f40e29a7214e`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
