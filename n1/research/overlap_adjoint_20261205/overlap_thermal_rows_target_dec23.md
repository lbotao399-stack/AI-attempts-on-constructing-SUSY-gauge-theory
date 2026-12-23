# Physical gluino sources at a vanishing mass in the action

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 at C18, D01, D02,
D04 and D10. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Output [adjoint overlap](./).
Input main **e33239fdb4ee7047e5822ec146d0c60072a9b62f**,
map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
All input paths in this packet use that revision.

## 1. Estimate to test

At [physical valence masses §§1–4](overlap_valence_physical_dec23.md),
blob **ae189d795aa12bcf30f67fb174bf27d745bf8b89**, the action is
massless but the extra rows carry a multiplier. Four ordinary
rows can see a full quartet missed by this prescription.
[Unmodified forces §1](overlap_edge_target_dec23.md),
blob **73cfa5305660856a9575bb1f6826729fc9cf01fb**, keeps the same
mass throughout, but requires a divergent bare mass in physical
units. [The positive-mass cell theorem](overlap_uniform_cell_readings_dec13.md)
leaves a diagonal spin matrix inside the Pfaffian.

Test the physical smears in (1) of unmodified forces, **retaining
every ordinary row**, at one mass in the action, probes, equations
and denominator. Require a window extending down to
$m/a=\beta^{-1/10}$, all ordered lists including same-cell
coefficients, both chiralities and all zero-mode poles of the
massive covariance. Seek a bound in the full generating series
at fixed source radii. Estimate the low-mode projection of the
actual link-dependent rows. A bound on the fraction of low
modes, independent Haar integration in place of the physical
vacuum or off-diagonal convergence alone cannot supply this.
Test the joint limit with physical gauge paths including the
seam signs and the exact mixed contacts. Obtain independent
technical and scope review before seeking credit.

## 2. Gauge law and probes

Use [the smooth gauge product](gauge_weight.md), periodic gauge
and spatial spin, true antiperiodic time and [the positive
Majorana exponent with charge $C$](measure_and_chiral.md).
With the original Hermitian Wilson kernel $H$ and chirality
$\Gamma$ put
$$
 D=(1+\Gamma\,\mathrm{sign}(H))/2,\quad D_m=m+(1-m)D,\qquad
 d\mathbb P_m=p_m\,d\mu_\beta/Z_m,\quad
 p_m=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},
 \quad Z_m=\int p_m\,d\mu_\beta .
$$
Here $d\mu_\beta$ includes the gauge weight times product
probability Haar. The [November polarity identities and
WilsonFrame.overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
at blob **87963f7dd352d0ef4ef29b075298251b2d95ad86** apply on
the support since $H^2\ge1/2$. Thus $2D-1$ is unitary and
$$
     D^\dagger D=DD^\dagger=\operatorname{Re}D,\qquad
     D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D .
$$
For the form estimate use the [November Wilson increments and
six commutator bounds](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L215),
in their [localized form (3)](plaquette_low_mode_count.md)
at blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**.
All site shifts are unitary with adjoint color, the same spin
seam and spin-independent transport.

For $j\to\infty$ take exactly the sequence of unmodified forces,
with $g^2=4/\beta$ and the same allowed $\xi$,
$$
 b=3^j,\qquad a=(32b)^{-1},\qquad
 d=3^{\lfloor\log_3(1+\log(1+j))\rfloor},\qquad N=32bd,\quad
 \beta=\frac{3}{\pi^2}\log(1/a)+\xi e^{-(32b^2)^8}.
$$
Thus $V=N^4$, $\beta/\log N$ stays in a compact positive
interval and the physical side $d=aN$ grows at most as
$C\ell$, $\ell=1+\log\beta$. We also test $d=1$ for a fixed
physical torus with the same bare parameters. Use the prescribed
thermal signs, with a consistent lift for transported spinors.
The proposed masses $a\beta^{-1/10}\le m\le1$ retain every
component in the original law. An assertion at $m=0$ below will
be explicitly identified.

For the inserted rows in a cell with offsets $(x,y,z,t)$ take
the [six runs of unmodified forces §2](overlap_edge_target_dec23.md)
in directions $y,z,x,t,x,t$ of lengths
$$
     y,\quad z,\quad (x-P)_+,\quad (t-P)_+,\quad
                    \min(x,P),\quad \min(t,P),\qquad P=\lceil\beta^{14}\rceil .
$$
Write $R_v$ for the transport to the cell corner in the adjoint,
with the spin sign. Include also the four runs $x,y,z,t$ as a
second specified choice. Both end in a long time segment except
in a thin initial layer. These are paths of inserted physical
observables. Keep the actual ternary blocking of
[the original density](uv20_exact_blocking.md) unchanged.
Do not identify either path with its digit-by-digit coisometry
or a marked valence row.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
