# Physical incidence and volume-independent regional square estimates for (10.5)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/19136339480bea8a69e710ec997bc10138ead248) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/83dd3775d5ede3bf9f80078badd3e6de11fbae09) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For §10.1, use the literal T0 step of [JointBox](../JointBox/README.md). Its assumptions are positive coarse side $M$, fine side $LM$, positive $L,J$, $0<\delta_Q\le 1$, $1/2-20\delta_F^2>0$, $K\ge0$ and $0\le Cn\le Kp$, where $p=2(J+3)L+1$. Set $P=p+2L$ and $W=2J+9$. Use the same coefficient $C$ in (10.5),

$$
C=8[2(2J+7)(K(2J+7)+4(2J+9))+(2J+9)]/\delta_Q.
$$

Take any set $S$ of sorted coarse plaquettes. [Previous](Previous.lean) constructs the union $T$ of actual physical fine plaquettes read by their $P$-boxes, and [Support](Support.lean) the union $B$ of their positive boundary keys. Then $|T|\le6P^4|S|$ and $|B|\le4|S|$. Each physical fine plaquette occurs at most $6W^4$ times with multiplicity. Indeed [Origin](Origin.lean) and [Overlap](Overlap.lean) recover an occurrence from that plaquette, the output direction pair and four lifted coordinate quotients by $L$. The proof includes boxes larger than the period.

By [Perimeter](Perimeter.lean) each positive bond occurs exactly six times over the full output plaquette set, also on a torus of period one. Cauchy–Schwarz costs four on its boundary. With $Q$ the same tagged predictor, [Predictor](Predictor.lean) and [Comparison](Comparison.lean) give, for every $\epsilon>0$,

$$
\begin{aligned}
\sum_{q\in S} r(Q_q)^2
&\le (6W^4C)^2 \sum_{p'\in T} r(U_{p'})^2,\\
\sum_{q\in S} r(V_q)^2
&\le (1+\epsilon)(6W^4C)^2\sum_{p'\in T} r(U_{p'})^2
  +24(1+\epsilon^{-1})\sum_{e\in B} r(V_e Q_e^{-1})^2 .
\end{aligned}
$$

Here $P^4\le W^4 L^4$ cancels the squared smoothing power $L^{-4}$. The constants are independent of $M,L$ at fixed $J,K,\delta_Q$. Nonzero joint weight suffices. For a nonzero partial reverse product, include each corner site key of $S$. These estimates require no oddness.

For odd $L$, [Fields](Fields.lean), [Slots](Slots.lean) and [Supply](Supply.lean) additionally populate the original seed comparison rows. The supplied operator and threshold data are retained. At each coarse anchor the fine, noise and coarse slot bounds are $6L^4,4,6$. The window radius is $J+10$, with respective input entry caps $CW^4/L^2,4$ and reverse count at most $6(2J+21)^4$. Only the comparison input is discharged. The tree link estimate for literal choices, differentiated operator prices and the full integrated (12.9) remain open.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PhysicalComparison
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,889 upstream and 24 local modules use 128 library imports. Replay counted 16,836 constants, 7,412 named roots including 83 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `20a2d2a1d4b03e8761a5a2dd5589b3a3968345f6c2f94cfdc6cdc72f84631c9a`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
