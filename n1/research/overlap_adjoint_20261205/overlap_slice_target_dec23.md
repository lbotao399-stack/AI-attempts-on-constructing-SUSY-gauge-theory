# Strictly local color frames for adjoint-overlap physical sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
overlap-adjoint-20261205, adjoint overlap C14, C18, D01, D02,
D04, D06, D07, D10 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **825c5fbbd6a0b18abe2360c1a7fb308fbb7aeab9**.
Map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
Output [adjoint overlap](./). Use that main for prior results.

## 1. Physical data and first missing estimate

Keep [the actual regulator, boxes (1)–(5)](overlap_massless_boxes_dec23.md),
blob **d59b0d2e1ca7ac0da377eebe1455922f92e6d2cc**,
including the original allowed $\xi$,
$$
 a=(32\cdot3^j)^{-1},\quad \beta=4/g^2=
 3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8},\quad
 N=32\cdot3^i,\quad i\ge j,\quad 0\le m\le1 .
$$
Use the smooth positive-type gauge weight, periodic gauge links
and spatial spin, antiperiodic time and the full exponent
$+\lambda^T C D_m\lambda/2$ with the original charge $C$.
In particular $p_m=\operatorname{Pf}(CD_m)$,
$Z_m=\int p_m\,d\mu_\beta$ and
$d\mathbb P_m=p_m\,d\mu_\beta/Z_m$. The
[November polarity, WilsonFrame.overlap and gw, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**,
apply by the support bound $H^2\ge1/2$ on the Hermitian
Wilson kernel. With chirality $\Gamma$ the factor
$2D-1=\Gamma\,\mathrm{sign}(H)$ is unitary. Thus
$$
 D^\dagger D=DD^\dagger=\operatorname{Re}D,\quad
 D_m=m+(1-m)D,\quad |D_m|^2=m^2+(1-m^2)|D|^2 .
$$
For [bands (1)](overlap_massless_bands_dec23.md) a long run
near a path endpoint was essential. Test the full projection
$\Pi_t=\mathbf1_{[0,t]}(|D|)$ including its exact kernel
for **local** gauge-invariant odd fields with no long run,
at $t=\beta^{-1/10}$, in the full thermal measure. Use
the original $a^{3/2}$ equation and $a^{5/2}$ ordinary
site weights and the same equation self-contraction removal.
Determine the whole exterior limit down to a mass with
$m/a\to0$ in action, fields and denominator together. At
zero itself test the undivided polynomial, explicitly
retaining the unestimated saturated sector. Require
distinct technical and scope review.

## 2. Frame and profiles

At each site take the two plaquettes in directions $(-1,-2)$
and $(-1,-3)$ for the spatial axes numbered $1,2,3$.
For a plaquette product $q_0 1-i\boldsymbol q\cdot\boldsymbol\sigma$
in Pauli matrices use the real column $\sqrt\beta\,\boldsymbol q$.
Take the ordered orthonormal frame of the two columns by
Gram–Schmidt and the oriented normal. Its transpose $R_x$
acts on the adjoint at this same site. Under a gauge rotation
the columns and all three frame vectors rotate together.
Off the full-rank set set the frame to zero. Two private
links give independent Haar variations of the two plaquettes
at fixed remaining links. Thus this exceptional set is Haar
null at each cutoff, also for all the original undivided
minors. Both fields have spatial radius at most two, apart
from the original exponentially local $D_m$ in the equation.
There is no smoothing of a plaquette in the observables.

Use $v(x)=a^2 R_x^T f(ax)$ with the original spin and frame
indices in a fixed compact lift, $f$ smooth with sup and
first derivatives bounded by one. Work inside a tile of
$n=16\cdot3^{j+c_0}$ sites per side with fixed physical
margin, $i\ge j+c_0$ and fixed nonnegative $c_0$. The
tile may be translated. The spin seam is placed outside
that lift by the signed change of variables. Every compact
test fits for a sufficiently large fixed $c_0$. Use also
complex conjugates and constant unitary spin maps before
testing the projection. No common color direction may be
fitted to an individual low mode.

In addition to the three unit components allow the first scaled
face vector itself as a fourth covector, with independent
profile and unchanged site factors. Thus the calculation also
needs uniform integrability and the first two radial moments
of the first face. This is a magnetic multiplier of an
ordinary or equation row. The full physical current carries
two additional inverse powers of spacing.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
