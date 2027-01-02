# The second mass coefficient grows with the number of sites

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/240bd4663c193dfad2fe652a355b3d59fd2ff983) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f95c91d8f0f558fc0f12b2e7cf8104e71740c7be) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For even side $n\ge 4$, take the [physical mass coefficients](../MassPolynomial/README.md) $Z_j$, with $Z_0$ the massless denominator. The complete one-link U01 Wilson matrix $X$ has dimension $N=12 n^4$. The shift includes the original spin seams.

## A deficit in the Gram trace

[Return](Return.lean) adapts the trace argument of [Paper.PairFlip in HoppingTrace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4da3d46312ee5d14b7c90e0e6d07d9a11a8f9d4e/formal/overlay/Paper/HoppingTrace.lean) (blob `00d3ecf925724cb49b0af96c91703e1f5d544c83`) to this frame. Each Wilson increment minus the identity is unitary. Two forward steps on one axis have no return for $n\ge3$. Distinct axes give vanishing mixed traces, even for noncommuting translations. Consequently

$$
\|X\|\le7,\qquad
\operatorname{Tr}\big[(X-X^\dagger)^\dagger(X-X^\dagger)\big]=8N.
$$

At nonzero gauge density put $P=\operatorname{sign}(H)H$ for the Wilson Hermitian matrix $H$ and $Y=2(D-1)$ for the overlap matrix $D$. [Deficit](Deficit.lean) proves

$$
P=P^\dagger,\quad P^2=X^\dagger X\le49 I,\quad
YP=X-P,\quad YY^\dagger=4(1-D^\dagger D).
$$

Thus
$$
8N\le 4\operatorname{Tr}(YP^2Y^\dagger)
\le 16\cdot49\big[N-\operatorname{Tr}(D^\dagger D)\big],
\qquad \operatorname{Tr}(D^\dagger D)\le\frac{97}{98}N.
$$

## Second coefficient

Write $p_j$ for the coefficient of mass power $j$ in the original oriented Pfaffian. With $x$ a Gram eigenvalue and $c=98/97$,

$$
1-x-x(2c-1-c^2 x)=(1-cx)^2.
$$

[Moment](Moment.lean) applies this to each factor $x+(1-x)m^2$ of the fourth power. When $p_0>0$, the first coefficient gives $p_1=0$. The second gives

$$
4p_0^3p_2\ge p_0^4\big[(2c-1)N-c^2\operatorname{Tr}(D^\dagger D)\big]
\ge p_0^4 N/97 .
$$

When $p_0=0$ use $p_2\ge0$ directly. After gauge integration [Scale](Scale.lean) gives, for $j\ge2$ and fixed physical side $L=na>0$,

$$
\frac{Z_2}{Z_0}\ge \frac{3}{97}n^4,\qquad
\frac{1}{Z_0}\sum_{\substack{0\le i\le j\\\mathrm{mass\ powers}}}Z_i a^i
\ge1+\frac{3}{97} L^2 n^2 .
$$

The partial sum divided by $Z_0$ tends to infinity as $n$ increases, with arbitrary running coupling. This rules out a uniform estimate by the displayed partial sum. The conclusion does not extend to a partial sum multiplied by shrinking test norms. It implies no divergence of the [capped comparison](../CappedModes/README.md) or actual physical request. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WilsonDeficit
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,044 upstream and 4 local modules use 128 library imports. Replay counted 20,210 constants, 8,210 named roots including 30 local, and 54 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `e60d64eeee4ee6b4bd1eeade97a50c241db8f9b7b3ab1091b2f348fb69632767`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
