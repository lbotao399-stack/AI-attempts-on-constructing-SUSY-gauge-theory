# Connected selections on the actual Gaussian ratio supports

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5388a4c5ce97e3c7cd1d3c1a97f5fdf3f3028b6a) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5f81952afa31caa992f07209b0b3ee5379a97609) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual](Actual.lean) supplies [Stage](Band.lean) on the complex comparison band and [Canonical](Canonical.lean) at $g=g_0$, $\beta=g^{-2}$ with the $20r$ supports. Each support includes every ordered read and its full neighborhood. The [physical locality theorem](../PrimitiveRatios/README.md) uses its stated cutoffs.

## Distinct selections

Let $A_i$ denote the support of label $i$. A finite selection $Y$ is [attached](Components.lean) to $S$ if each overlap component meets $S$. At one site the nonempty attached selections are precisely the connected selections containing the site in their union. Coordinates within a label can repeat.

Write $d_r$ for the minimum connected cover number. With $\sigma$ the window decay, $K_c=yK$ the complex comparison ceiling, and $K_c=K$ at the real coupling, [Physical](Physical.lean) and [Small](Small.lean) give

$$
V=(2r+1)^4,\qquad L=e^{2+8K_c}e^{-\sigma r/200},\qquad
VL\le\tfrac12,\qquad
\sum_{\substack{i\\x\in A_i}}p_i e^{(\alpha+1)d_r(A_i)}\le L.
$$

Here $p_i$ is the square-root price or its common envelope multiplied by $e^{2+8K_c}$. [Delete](Delete.lean) removes a chosen hit from the alphabet. The induction in [Forest](Forest.lean) bounds the sum without adding any multiplicity to the target. [Cover](Cover.lean) joins the covers along physical overlaps. [Tilt](Tilt.lean) pays $|A_i|/V$ out of one unit of $d_r(A_i)$.

For $0\le f(Y)\le C\prod_{i\in Y}p_i$ and $A(Y)=\bigcup_{i\in Y}A_i$, [Tails](Tails.lean) proves absolute summability and

$$
\sum_{\substack{Y\ \mathrm{attached\ to}\ S\\ |Y|\ge d}}
 f(Y)e^{\alpha d_r(S\cup A(Y))}
 \le C e^{\alpha d_r(S)+|S|/V}(VL)^d ,
$$

$$
\sum_{\substack{Y\ \mathrm{connected}\\x\in A(Y),\ |Y|\ge d+1}}
 f(Y)e^{\alpha d_r(A(Y))}
 \le C L(VL)^d .
$$

## Integrated terms

[Generated](Generated.lean) applies both estimates to the marginal integral of the absolute value and the modulus of the signed active integral. The latter uses the exact projection. For complex $\beta$ the full active integral of the absolute value has the [additional dimension multiplier](../GeneratedSeries/Transfer.lean). The multiplier is one at the real coupling.

The ratio estimate uses only fixed scalar bounds. The component factor $C$ is the original [cost](../GeneratedSeries/Cost.lean), retaining owner, Wick, rare-event, polynomial score and marginal dimension costs. The primitive data and live injection are fixed across selections. Cancellation, changing histories, derivative estimates and the remaining factor families are open here. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RatioGas
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,240 upstream and 18 local modules use 101 library imports. Replay counted 10,719 constants, 5,014 named roots including 62 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `09a5a20c7eab0e8ce780334491e2c4e06b2583a4e562dc0e16a7f22a93c4db83`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
