# Geometric convergence of the corrected finite Pfaffian

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0d89160698283c042b5a73aaf6b23b48f096d79e) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/97b3e87932479e42c95450eb71cc365008229d9a) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the [two-mass comparison](../MassPair/README.md) on the original finite massless law, with the same $D,K_m,X,G,R,p_m,p_v$. Write $P=p_m^2/p_v$ and $Q_j$ for the corrected comparison at iteration $j$. Take $0<m$, $0<v\le 1$ and $v^2=2m^2$. All pointwise vacuum formulas below require nonzero gauge density. No inverse of $D$ occurs.

## Squaring the defect

[Calculus](Calculus.lean) corrects by a polynomial, starting with the identity matrix $B_0$.

$$
Y_j=1-(1-X^2)B_j^4,\qquad B_{j+1}=B_j(1+Y_j/4).
$$

For each eigenvalue $x$ of $Y_j$, [Bounds](Bounds.lean) uses

$$
0\le 1-(1-x)(1+x/4)^4
=\frac{x^2(160+80x+15x^2+x^3)}{256}\le x^2,\qquad 0\le x\le1.
$$

Thus $\operatorname{tr}Y_j\le\operatorname{tr}((X^2)^{2^j})$. The [charge identity](Charge.lean), [norm estimates](Price.lean) and [determinant](Word.lean) all use the same $B_j$.

$$
\begin{aligned}
(R B_j)^{\mathsf T}CD(R B_j)&=CG B_j^2, &
(G B_j^2)^\dagger(G B_j^2)&=1-Y_j,\\
Q_j&=P/\det B_j, &
\det(1-Y_j)&=(p_0/Q_j)^4,\\
\|D R B_j\|&\le1, &
\|R B_j\|&\le(5/4)^j\sqrt{\sqrt2/m}.
\end{aligned}
$$

With $m$ equal to the spacing $a$ and $0<a\le1/\sqrt2$, each transformed smeared gluino row costs at most $(5/4)^j\sqrt{\sqrt2}\,a^2\|f\|_2$. An equation row costs $a\sqrt a\,\|f\|_2$.

## Error at zero mass

[Geometric](Geometric.lean) uses $Q_j/Q_{j+1}=\det(1+Y_j/4)\ge1+\operatorname{tr}Y_j/4$ and $Q_j-p_0\le Q_j\operatorname{tr}Y_j$ to prove

$$
0\le Q_{j+1}-p_0\le\tfrac45(Q_j-p_0),\qquad Q_0=P.
$$

Consequently $Q_j$ decreases to $p_0$ even on its zero set. The absolute error is at most $(4/5)^j$ independently of the finite side. [Integral](Integral.lean) bounds $Q_j-p_0$ after gauge multiplication by the same density times

$$
\min\left\{Q_j\min\{1,\operatorname{tr}((X^2)^{2^j})\},\ (4/5)^j(P-p_0)\right\}.
$$

Write $d\mu$ for product Haar measure times the original gauge density, $Z_0=\int p_0\,d\mu$ and $E_j$ for the integral of the last minimum against $d\mu$. [Events](Events.lean) proves that the absolute difference of probabilities of any measurable gauge event under the separately normalized $Q_j$ and $p_0$ laws is at most

$$
\frac{E_j}{\int Q_j\,d\mu}\le (4/5)^j\frac{\int P\,d\mu-Z_0}{Z_0}.
$$

For the undivided massless word $W$, path density $p$, row bounds $B_i$, unrestricted positions $S$ and measurable forcing event $E$ of [MassPair](../MassPair/README.md), [Path](Path.lean) proves

$$
\frac{\int_E|pW|}{Z_0}\le
e^{-t}\left(1+\frac{E_j}{Z_0}\right)
\left((5/4)^j\sqrt{\sqrt2/m}\right)^{|S|}
\prod_{i\in\mathrm{source\ positions}} B_i .
$$

The left integral uses product Haar times the path reference measure. The normalized error still contains $Z_0$, and unrestricted rows can grow with $j$. The rate alone supplies neither the uniform physical source estimate nor (12.9). No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PowerTrace
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,013 upstream and 9 local modules use 128 library imports. Replay counted 19,315 constants, 7,946 named roots including 92 local, and 53 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `235c06bf8c41c4a58e76a58c0d1e6ca5d7bbfca1b846bcc2f42fc72269972530`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
