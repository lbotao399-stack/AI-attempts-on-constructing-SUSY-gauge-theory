# Gauge smoothing in the original overlap integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **69ede0f86d4eaa9cc1ea3e737c133e47cab07399**.
Output [adjoint overlap](./). Map 1.11.0, ledger
**5a50479e5a97341fbc6fd2fd20b554196b3eae2d**,
assessment **d67d3b566d1d7943d558abfc2741ea84d8853b8b**.
Earlier inputs below refer to this main.

## 1. How much accuracy is needed

Keep the [thermal law and positive test](overlap_thermal_density_target_dec24.md)
with [the November half normalization, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
Thus $N=32\cdot3^i$, $V=N^4$, $\beta=4/g^2$,
$\beta/\log N$ in a compact positive interval and
$\ell=1+\log\beta$. Use periodic links and spatial spin,
antiperiodic time and the complete [collar](gauge_weight.md).
For the Hermitian Wilson kernel $H$, chirality $\Gamma$
and Majorana charge matrix $C$, use
$$
 \begin{aligned}
 D&=(1+\Gamma\,\operatorname{sign} H)/2,\qquad
 D_m=m+(1-m)D,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\qquad
 Z_m=\int p_m\,d\mu_\beta,\qquad
 d\mathbb P_m=p_m\,d\mu_\beta/Z_m .
 \end{aligned}
$$
Here $\mu_\beta$ includes the gauge factors and product probability
Haar. Write $\mathbb P_{\rm g}=\mu_\beta/Z_{\rm g}$ for
its normalization. For fixed $B>b_0>0$ keep
$e^{-B\beta}\le m\le e^{-b_0\beta}$. Put
$v=e^{-b_0\beta/2}$ and $t=m/\sqrt{1-m^2}$.

A sufficient estimate for [C14.1 §3](../../milestones/spectral_sources_1_11.md)
on the [original physical window](overlap_thermal_probe_rows_dec24.md) is
$$
                 \log(Z_v/Z_m)\le C V\beta^{-3-\epsilon},
                         \qquad \epsilon>0.                         \tag{1}
$$
Indeed if a singular value $x$ of $D$ satisfies
$x\le e^{-3b_0\beta/4}$, the ratio of the corresponding singular
values of $D_v,D_m$ is at least $e^{b_0\beta/4}/\sqrt2$.
Use $|D_m|^2=m^2+(1-m^2)|D|^2$, which follows from the
self-adjoint involutions in the donor. Every other ratio is at
least one. On these other slots $t^2/(x^2+t^2)\le2e^{-b_0\beta/2}$
eventually. Taking the half product and Jensen gives
$$
 \frac1V\mathbb E_m\operatorname{Tr}\frac{t^2}{D^\dagger D+t^2}
 \le \frac{16}{b_0\beta V}\log(Z_v/Z_m)+24 e^{-b_0\beta/2}.
$$
This includes all zero modes. Apply the positive test cited above.
The [available free comparison](overlap_thermal_density_pressure_dec24.md)
has a common first correction but its two error bounds taken
separately cannot give (1).

## 2. Calculation on the gauge field

Use the original fundamental plaquette deficit sum $E_{\rm tot}$.
For a gauge invariant regularized log determinant $W$ test whether
the negative gradient flow of $E_{\rm tot}$ gives a velocity
$\mathcal V$ for which $W-\mathcal V E_{\rm tot}$ is below the
required precision. A length $R$ with $R\ge\beta^{7/10}$ would
suffice for an error per site $C\ell^C/(\beta R^3)$.
The [segment estimates (2)–(3)](overlap_path_frames_dec20.md),
blob **fce3c4490e43dc681093f84d88351bfb097676f1**, give the
starting regularity. Check the non-Abelian equation,
the dependence on the original links, and the Jacobian in Haar
measure. Keep separate the estimates on passing regions,
the cost of the rejected regions and the complete normalization.
Use independent technical and scope reviews. No change of
the physical links in the observables is allowed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
