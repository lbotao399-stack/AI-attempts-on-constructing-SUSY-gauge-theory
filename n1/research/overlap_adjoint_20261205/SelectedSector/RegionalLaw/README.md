# Regional energy and excess under physical block compositions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7f8b8683f29b88ee281e2a24e2a93af36538d9d9) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bafbd78b708b3de86cc4c41e1a258cead3dad6b6) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For §§7.1 and 10.1 take a [run](Run.lean) of one or more of the literal T0 transitions of [WilsonMoment](../WilsonMoment/README.md). Each step has the stated hypotheses there, including $p\le Cn$, $0<\beta\kappa$ and $J>0$. At each join the output side and selected plaquettes are exactly the next input side and predecessor region. The transition parameters may vary. Matching them to the physical trajectory is a further condition.

Write $P(U,V)$ for its composed density, $I,O$ for the input and output regions, and $E$ for the sum of squared plaquette chords over the indicated region. With $t=\beta\kappa$, the boundary keys $B(O)$ and the coefficient $G$ of [the one-step bound](../WilsonMoment/README.md), [Literal](Literal.lean) and [Scale](Scale.lean) give a positive interval of tests. The single-step parameters and the recursion in execution order are

$$
(H,A,B)=\left(t/192,2G^2,288|B(O)|/t\right),
\qquad
(H,A,B)\quad\text{then}\quad(K,C,D)\longmapsto
\left(\min\{K,H/\max(1,C)\},CA,D+CB\right).
$$

For all event estimates use $0\le r\le H$ and integrable incoming densities. Every normalized massless statement assumes even input side at least two. Source requests also require positive spacing, nonnegative microscopic coupling and bounded Borel rows.

For $0\le r\le H$ and every fine field $U$,

$$
\int P(U,V)e^{r E_O(V)}dV\le e^{r(B+A E_I(U))}.
$$

For a measurable event forcing $E_O(V)\ge z$, [Decay](Decay.lean) bounds the integral of the norm of the pushed density by $e^{r(B-z)}\int \|f(U)\|e^{r A E_I(U)}dU$. [Vacuum](Vacuum.lean) also gives the normalized bound $e^{r(B+A |I|/14400-z)}$ by the actual microscopic collar. [Mark](Mark.lean) preserves the original massless U01 numerator and U02 denominator on the same run for each ordered finite source request with bounded Borel rows on an even input side at least two.

For every measurable joint event $F$ implying $E_O(V)-A E_I(U)\ge z$, [Compensated](Compensated.lean) and [Joint](Joint.lean) remove the incoming moment. With $Z$ the positive massless denominator, $v$ its real vacuum integrand and $f$ the undivided word,

$$
\frac{1}{Z}\int_F P(U,V)v(U)\,dU\,dV\le e^{r(B-z)},
\qquad
\left|\frac{1}{Z}\int_F P(U,V)f(U)\,dU\,dV\right|
\le e^{r(B-z)}\frac{\int \|f(U)\|dU}{Z}.
$$

This controls the excess. The rate interval can shrink with depth and the absolute source ratio is still present. Uniform all-scale bounds on the total energy, the stationary trajectory and the full interacting hierarchy of (12.9) remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RegionalLaw
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,933 upstream and 11 local modules use 128 library imports. Replay counted 17,115 constants, 7,522 named roots including 27 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `a36f1580b55b29aa6f3977aceb14afff84f2fe17df94ef938f9ae99b4f32b2a6`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
