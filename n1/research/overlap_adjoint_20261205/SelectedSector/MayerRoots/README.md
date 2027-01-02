# Integrated connected tails for ordered ratio derivatives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6e006b4d72f3d4a8f06c5779c290ed429f832c8c) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7d6b951367a5f9f7254af003de49c86b7cdfb0a0) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Band](Band.lean) and [Actual](Actual.lean) combine the [joint estimate](../MayerDerivatives/README.md) of (10.27) with the direction transfer in §12.2. A finite selection $v$ consists of distinct ordered ratio labels, each with its full numerical read halo of radius $Hr$. Let $A_v$ be the union of those supports. On one positive definite joint covariance bounded by $KI$, including the actual window covariance restricted to the chosen coordinates, consider

$$
f_v(z)=\left(\partial^n\prod_{\gamma\in v}(\exp(\phi_\gamma(z))-1)\right) F_v(z),
\qquad n\le N,\qquad \|F_v\|_{4/3}\le C.
$$

The raw ordered generators have origin $o$ and weight power $P$. The insertion can depend on the selection and the same Gaussian variables. The derivatives act on the indicated product at fixed coordinates.

For every integer $d\ge0$, the [counted theorem](Counted.lean) proves

$$
\sum_{\substack{|v|\ge d+1,\ o\in A_v\\ v\ \mathrm{connected}}}
 e^{\alpha d_r(A_v)}\int |f_v|\,d\nu
 \le C\exp\!\left(-\frac{\sigma r}{1600}(d+1)\right).
$$

Here connection uses support overlap, $\sigma$ is half the weighted window rate, and the coupling delay depends on the admitted scalar parameters, order, halo, covariance ceiling and output exponent. The bound also holds for the sum of moduli of the integrals. [Transfer](Transfer.lean) and [Compare](Compare.lean) pay once for the diameter of the full support and use $2^N$ per distinct label. [Decay](Decay.lean) absorbs the volume and derivative polynomials.

For a region $S$ containing $o$, require every component to meet $S$ and $|v|\ge d$. With $V=(2r+1)^4$ and $L=e^{2+8K-\sigma r/800}$, the [corresponding bound](Tails.lean) with cover of $S\cup A_v$ is

$$
C\,\mathrm{loss}(N,P,r)\,
e^{(\alpha+1)d_r(S)+|S|/V}(VL)^d.
$$

[Exchange](Exchange.lean) and [Select](Select.lean) give almost-everywhere absolute convergence, integrability and equality of the sum of integrals and the integral of the sum, also for complex selection weights dominated by the specified cover weight on either subfamily. These are bounds on the already differentiated factors. Differentiation of the insertion, Gaussian law, integral or infinite sum is outside this result. History-dependent support closure, repeated label gases, the full mixed components of §12 and the all-depth RG hierarchy remain open.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MayerRoots
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,319 upstream and 13 local modules use 101 library imports. Replay counted 11,067 constants, 5,236 named roots including 31 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `512273bd2dac6403d1a2a5d99745e5e0119bd3b984dd888f01a69502abd425ff`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
