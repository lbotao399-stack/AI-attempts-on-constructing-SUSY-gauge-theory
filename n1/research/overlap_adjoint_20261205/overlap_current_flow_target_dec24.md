# Testing the physical current against the soft overlap spectrum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2 and D01.2
at C18 and E13.2. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Output [adjoint overlap](./).
Input main **ecbd69174f58de0c81351b4601b8668d4b899e75**,
map 1.11.0, ledger **07af087eb41a8178346ff6de3d4ce44caab6a7a1**,
assessment **834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
Earlier repository inputs in this packet use this main.

## 1. Missing estimate

In [the joint series (1)–(5)](overlap_joint_series_dec24.md),
blob **a0905175548316b285741d9b75c450abaca3c71d**, each
[physical current](overlap_clover_current_dec23.md) costs
two further inverse powers of the spacing. Keep those powers.
The original low-mode estimate [§§1–4](overlap_current_products_low_dec23.md),
blob **d4702df76a75783c152df0a8772668a81472d0b6**,
costs $t(1+|\log t|)$ in norm down to
$t=((1+\log\beta)/\beta)^{1/4}$ on the indicated volumes.
Its use in [the current pair (4)](overlap_current_products_residue_dec23.md)
requires $m\ge\beta^{-1/2}(1+\log\beta)^3$.

The first test is a bound by **two** powers of the
spectral height, up to logarithms, through length
$\sqrt\beta$, with no restriction on the number of
spatial or thermal periods at fixed spacing. Test the
original normalized law even at $m=0$. Require a separate
control of the error at the bottom of the band before
using the estimate on any inverse. Test products of
the unmodified currents in a regime where that error
can be summed. Check the unmodified critical insertions
separately, keeping saturated contributions.

## 2. Physical data

Use [the thermal prescription (1)](overlap_massless_boxes_dec23.md)
with its allowed $\xi$, periodic links and spatial spin,
antiperiodic temporal spin and the original smooth collar.
For cutoff exponent $j$ and period exponent $i\ge j$,
$$
 \begin{aligned}
 a&=(32\cdot3^j)^{-1},\qquad N=32\cdot3^i,\quad V=N^4,\\
 \beta&=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8},
       \qquad\ell=1+\log\beta .
 \end{aligned}
$$
Write $\Gamma$ for chirality and $H$ for the Hermitian adjoint
Wilson kernel. The [gap, lines 128–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L215)
holds on the gauge support by [the plaquette estimate](plaquette_low_mode_count.md).
[Safe.polar_square, Safe.polar_star, WilsonFrame.overlap and gw, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**, give a
self-adjoint involution by spectral calculus on $H^2\ge1/2$.
Thus $2D-1$ is unitary for the literal half overlap, and
$$
 \begin{aligned}
 D&=(1+\Gamma\operatorname{sign}H)/2,\quad A=\Gamma D,\quad
    A^2=D^\dagger D=(D+D^\dagger)/2,\\
 D_m&=m+(1-m)D,\qquad |D_m|^2=m^2+(1-m^2)A^2,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\quad
 Z_m=\int p_m\,d\mu_\beta,\quad d\mathbb P_m=p_m\,d\mu_\beta/Z_m .
 \end{aligned}
$$
Take $0\le m\le1$, the [positive Majorana exponent and charge
matrix](measure_and_chiral.md), the [original gauge density](gauge_weight.md)
$d\mu_\beta$ including probability Haar, and
$\mathbb P_{\rm g}=\mathbb P_1$.

For an increasing plane $p=\rho\sigma$ use all four leaves
of [the clover (1)](ward20_current_and_defect.md), blob
**b329e53892664337843c780a5750c964309e57af**. With a physical
spinor test $f$ use the counting column and the spectral projection
$$
 v(x)=a^2 f(ax)\otimes F_p(x)/g,\qquad
                 \Pi_t=\mathbf1_{\{|D|\le t\}} .
$$
Use smooth compact supports in a common physical lift with
fixed margin to its boundary. Equivalently take
$i\ge j+c_0$ for a fixed nonnegative integer $c_0$ large
enough to contain the support with margin in a tile of
side $16\cdot3^{j+c_0}$ sites. The physical insertion of
this one plane has weight $a^{-3/2}v^T\lambda$ before its
spin product. Use no mass floor in the physical measure.

The intermediate flow is the [negative plaquette gradient](overlap_thermal_flow_heat_dec24.md)
with its product metric. A curvature of this evolved field
is an auxiliary estimate only. Every final current uses
the clover of the **initial** field. The unrestricted
critical source theorem requires additional control below
the indicated heights and of local extensions at the
physical powers. Use separate analytic and scope review.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
