# Testing the original descending means far below inverse path length

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **7beccd82786addc38e44f9d60b9744d926c17701**.
Map 1.11.0, ledger **5a50479e5a97341fbc6fd2fd20b554196b3eae2d**,
assessment **d67d3b566d1d7943d558abfc2741ea84d8853b8b**.
Output [adjoint overlap](./). All local inputs use this main.

## 1. The missing estimate

[Physical means §3](../../milestones/spectral_sources_1_11.md)
requires ordinary rows in **all** multiplicities at a common
mass with vanishing physical bare mass.
[The previous reduction (1)–(4)](overlap_tree_window_cells_dec24.md),
blob **a899f92aaa589f5e940f4ca99f5bc791a9c8591e**, uses a
resolvent height just below inverse line length. Its derivative
price contains the reciprocal of the height. At a physical mass
this can grow exponentially in the bare inverse squared coupling.
[The restricted comparison (1)](overlap_path_floor_dec20.md),
blob **4d94e65425f52f08162a53d01109886f944598c0**, leaves the
complement of its gauge event in the original vacuum units.

Test an unpaired path passage with the full, moving low
spectral matrix at every height down to the physical one.
Require the changed links in the operator and the original
thermal probability. Quantify the accumulation across scales,
and isolate the small-cell term for arbitrary bounded
deterministic profiles. Distinguish the following three costs.
A bound for one passage need not sum across all resolutions.
A bound on cross terms leaves a diagonal. A rank bound at
exponentially small threshold does not control a projection at
a larger polynomial threshold. Seek separate technical and
scope reviews within Codex.

## 2. The gauge integral and tests

Use [the original law and stencil](overlap_tree_window_target_dec24.md),
blob **6e1a6e8fdbc0cd29fa25d22c2873753f1d46da70**.
On the four-dimensional torus of side $N=32\cdot3^i$ write
$V=N^4$, $\ell=1+\log\beta$ with $\beta=4/g^2$ and
$\beta/\log N$ in a fixed compact positive interval.
The links and spatial spin are periodic, time spin
antiperiodic. For the adjoint Hermitian Wilson kernel $H$,
chirality $\Gamma$ and original charge $C$, keep the
[November half overlap and polarity, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
With the positive Majorana exponent and the original
[smooth gauge product](gauge_weight.md) including probability Haar,
$$
 \begin{aligned}
 D&=(1+\Gamma\,\operatorname{sign}H)/2,\quad
 D_m=m+(1-m)D,\quad 0\le m\le1,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\qquad
 Z_m=\int p_m\,d\mu_\beta,\qquad d\mathbb P_m=p_m\,d\mu_\beta/Z_m,\\
 A&=\Gamma D,\quad B_t=\frac{t^2}{A^2+t^2},\qquad
 A^2=D^\dagger D=DD^\dagger=\operatorname{Re}D .
 \end{aligned}                                                       \tag{1}
$$
Here $t>0$ is a spectral test height. Changing $t$ never
changes $m$. In particular $B_t$ is one on every exact kernel.
We use counting norm, the original spin and color metrics and
complex multiplicities. The Wilson gap $1/2\le H^2\le49$
holds on support. The exponential kernel bound and the
commutator estimates used below refer to this auxiliary gap.

For a cell of ternary side $b\le N/32$, take any datum
$f(x)$ in the twelve spin-color slots with $\|f(x)\|\le1$
and the column
$$
                  v(x)=b^{-2}R_x^T f(x)
$$
in the cell, zero outside it. The signed adjoint transport
$R_x$ runs back to the corner along the [original blocked
mean](uv20_exact_blocking.md). Outward, each ternary place
in descending order uses coordinate-order runs, with
lengths zero, one or two times that place. The profiles
are fixed before sampling links. All bounds below are
uniform on these balls. A pair can have distinct data.
Keep the original thermal seam in any choice of lifts.
For constant basis data these columns are precisely the
adjoints of the twelve mean rows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
