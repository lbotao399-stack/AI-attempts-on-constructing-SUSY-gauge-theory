# The overlap valence limit at the original massless denominator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02 and C14 at C18,
D01 and D03–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Input main
**1c6319ede42017df88d5ea807e71d6373a247aee**.
Map 1.7.0, assessed main **4eef54d95c2534afee3efbff966a9bdc761a4da1**,
ledger blob **f0cdf8ab520c34c9612c20eecc07db6262ac2d47**.
Output [adjoint overlap research](./). Relative links outside
this packet denote that input main.

## 1. The missing estimate

[Physical valence rows](physical_valence_rows.md),
blob **1cb1330193a9581b41e857bd4e9ce38fbb9566d5**, and
[the marked blocking](conditional_valence_blocking.md),
blob **4c77bd214c9a6da11759c2fcd14e61f6b4356c71**,
use the **massless vacuum**. Their costs for every pair involving
a valence row grow inversely with the least physical valence mass.
[The sparse estimate](overlap_sparse_observations_dec13.md)
and [cell estimates](overlap_uniform_cell_readings_dec13.md)
at shrinking mass use the **massive vacuum**. Its signs cancel
the same massive Pfaffian. They cannot cancel the massless one.

Take $N=32\cdot3^i$, $V=N^4$, $A=N^3$ and $\beta/\log N$ in
a compact positive interval. Use the original smooth
[gauge product](gauge_weight.md) against probability Haar
$d\mu_\beta$, periodic gauge links and spatial spin, antiperiodic
time spin, [positive Majorana exponent](measure_and_chiral.md)
with charge $C$ and one adjoint gluino $\lambda$. Put
$$
 D=\tfrac12(1+\Gamma\,\mathrm{sign}(H)),\qquad
 D_m=m+(1-m)D,\qquad
 d\mathbb P_0=\frac{\operatorname{Pf}(CD)}{Z_0}\,d\mu_\beta,
 \qquad Z_0=\int\operatorname{Pf}(CD)\,d\mu_\beta .
$$
Here $\Gamma$ is chirality and $H$ the Hermitian Wilson kernel.
Use [November polarity and WilsonFrame.overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
On the [admitted Wilson gap](plaquette_low_mode_count.md)
the two polarity identities and $\Gamma^2=1=\Gamma^\dagger\Gamma$
give unitary $2D-1$. Thus $\operatorname{Re}D=D^\dagger D=DD^\dagger$
and $D^\dagger=\Gamma D\Gamma$. Consequently
$$
 D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D,\qquad
 \|mD_m^{-1}\|\le1,\qquad \|D D_m^{-1}\|\le1\qquad (0<m\le1).
$$
Only a marked **insertion** contains $D D_m^{-1}$.
The action, numerator integration and denominator retain $D$.

## 2. Test of the full sign and transport problem

Use the [actual ternary coisometry](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
Test the compression of the contractions above on arbitrary
rows, including joint products with their complex conjugates.
Ask whether changing a whole slab costs strictly less than
$A$ independent singular directions at polynomially small
mass. A global spectral count alone can cost order $V$.
A pointwise difference of inverses can grow as $m^{-2}$.
Test the estimate on a low eigenspace that has small but
nonzero tails in the slab, and retain its whole contribution.

Use any bound obtained to assess correlations of the original
physical marked rows at shrinking physical masses on the same
thermal sequence. Keep all block contacts and up to three
unmodified rows of one Weyl chirality. Distinguish separated
and coincident arguments and the four-bare saturation problem.
Check that any claimed limit uses $Z_0$ and does not pay a
total pressure estimate for a change of vacuum.
Require distinct technical and scope reviews.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
