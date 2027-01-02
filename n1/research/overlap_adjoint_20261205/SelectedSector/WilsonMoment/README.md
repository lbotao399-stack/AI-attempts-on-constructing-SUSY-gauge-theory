# Wilson partition ratios and integrated regional tails on the actual T0 transition

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e6b6fcfad71505e64b5b72f5e653d7ba142167a8) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/346fdee7b60b1afe78ad620637db5c2b05573693) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For §§7.1 and 10.1 take a positive step coefficient $t=\beta\kappa$ in the Wilson block law. This is the transition density. The incoming microscopic gauge weight still includes its original collar.

Write $Z(t)$ for [BlockNoise.normalizer](../BlockNoise/Single.lean) at parameters $t,1$ and $x$ for the real first diagonal entry of the fundamental matrix. Then

$$
Z(t)=\int e^{-t(1-x)}\,dU,\qquad 1-x=r(U)^2/2 .
$$

Right multiplication by a unit quaternion rotates the first coordinate into any one of the three transverse directions. [Identity](Identity.lean) differentiates the invariant Haar integral twice, using joint continuity on compact parameter intervals. Adding the three second derivatives gives [Equation](Equation.lean), and [Increasing](Increasing.lean) computes the corrected derivative.

$$
tZ''+(2t+3)Z'+3Z=0,\qquad
\frac{d}{dt}\left[e^{2t}(3Z+2tZ')\right]=-e^{2t}Z'\ge0.
$$

The quantity in brackets is strictly positive at zero. Consequently the normalized one-bond mean of $r^2$ is strictly below $3/t$. [Ratio](Ratio.lean) proves $t^3 Z(t)^2$ is nondecreasing on the nonnegative ray. For $0<s\le t$ this gives $Z(s)/Z(t)\le\sqrt{(t/s)^3}$.

At fixed tagged predictor $Q$, let $B$ denote any set of positive bond keys. Under the original normalized Wilson law [Product](Product.lean) proves

$$
\int\exp\!\left(a\sum_{e\in B}r(V_e Q_e^{-1})^2\right)dP_Q(V)
=\left(\frac{Z(t-2a)}{Z(t)}\right)^{|B|}.
$$

The identity holds for all real $a$. For $0\le4a\le t$ it is bounded by $\exp(6a|B|/t)$. At $a=t/4$ the sharper bound is $\left(\sqrt{8}\right)^{\,|B|}$.

Use [PhysicalComparison](../PhysicalComparison/README.md), with the extra lower bound $p\le Cn$ ensuring axial supply. For any sorted coarse plaquette set $S$ let $T$ be its exact predecessor, $B$ its distinct boundary bond keys and $G=6(2J+9)^4C$. Write $E_S$ for the sum of squared plaquette chords over $S$. For $\epsilon>0$, $r\ge0$, set $a=24r(1+\epsilon^{-1})$. [Step](Step.lean) averages the full supported site and bond mixture,

$$
\int e^{r E_S(V)}P(U,V)\,dV
\le e^{r(1+\epsilon)G^2 E_T(U)}
\left(\frac{Z(t-2a)}{Z(t)}\right)^{|B|}.
$$

Here $r$ in the exponent denotes the test parameter. At $\epsilon=1$, $r=t/192$, [Uniform](Uniform.lean) and [Tail](Tail.lean) give, for any measurable event $A$ forcing $E_S(V)\ge x$,

$$
\int_A P(U,V)\,dV\le 64^{|S|}
\exp\!\left(\frac{t}{192}\left[2G^2E_T(U)-x\right]\right).
$$

There is no cost for sites outside the selected support, independent of the torus period. This conditional estimate need not be small for a rough input. It does not establish uniform input-energy control through the interacting hierarchy, signed ratio estimates, (12.9) or a score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WilsonMoment
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,913 upstream and 20 local modules use 128 library imports. Replay counted 17,021 constants, 7,495 named roots including 83 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `7fa67c0ea3658b708ae0061d800d6fb78f9a6498b9d48e66cc18fb770a1d3cdb`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
