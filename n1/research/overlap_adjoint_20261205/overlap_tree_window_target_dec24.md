# The singular values seen by the descending overlap mean

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **dc8b8b5053bb54962f9aa5148cd8334f6c6baaba**,
map 1.11.0, ledger **5a50479e5a97341fbc6fd2fd20b554196b3eae2d**,
assessment **d67d3b566d1d7943d558abfc2741ea84d8853b8b**.
Output [adjoint overlap](./). All local inputs use this main.

## 1. The estimate at issue

[Physical means §3](../../milestones/spectral_sources_1_11.md)
requires any number of ordinary descending means, also when
the physical bare mass vanishes in the limit.
[The thermal rows (3)–(4)](overlap_thermal_boxes_rows_dec23.md),
blob **1a571264b7e3b2d6ccd7e7d34156c7b0039cd612**, allow only
one such ordinary tag. [Row spectrum (1)](overlap_row_spectrum_dec21.md),
blob **a57f6411adf0f73bd49067b6845d474537fc5ca5**, puts almost
all the weight **below** $\beta^{-3/5}$ in mean on the physical
cell. The missing estimate concerns the opposite end of the spectrum.
Test the small singular projection between two actual descending
rows in the measure of the same Dirac matrix. In particular
a bound on the unweighted rank does not settle the question.

## 2. Original integral and rows

Keep [thermal rows §2](overlap_thermal_rows_target_dec23.md),
blob **59e8a561bb12c6d94d86b729ec840b5f7800ff8b**.
Take $N=32\cdot3^i$, $i$ a positive integer, $\beta=4/g^2$
with $\beta/\log N$ in a compact positive interval,
$V=N^4$ sites, periodic gauge links and spatial spin,
antiperiodic time spin, and the [smooth gauge product](gauge_weight.md)
$d\mu_\beta$ including probability Haar on every bond.
For spin chirality $\Gamma$ and the Hermitian Wilson kernel
$H=\Gamma H_0$, use the [November polarity and WilsonFrame.overlap,
lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
For $0\le m\le1$ the original Majorana exponent is
$+\lambda^T C D_m\lambda/2$ with charge $C$. Thus
$$
 \begin{aligned}
 D&=(1+\Gamma\,\operatorname{sign}H)/2,\qquad
 D_m=m+(1-m)D,\qquad |D|^2=D^\dagger D,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\qquad
 Z_m=\int p_m\,d\mu_\beta,\qquad d\mathbb P_m=p_m\,d\mu_\beta/Z_m .
 \end{aligned}
$$
Use [the localized Wilson estimate (2)–(3)](plaquette_low_mode_count.md),
blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**, obtained from
[the November stencil and six commutators](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L215).
In particular $1/2\le H^2\le49$ on support. In counting norm
with the given spin and color metrics, for the four positive
unitary shifts $T_\nu$ including their spin signs,
$$
 \frac12\sum_{\substack{\nu\ \mathrm{axes}}}\|(1-T_\nu)\psi\|^2
       \le14\|D\psi\|^2+\langle\psi,W\psi\rangle .                 \tag{1}
$$
Here $W(x)$ is thirty times the largest adjoint plaquette chord
among faces having a vertex at distance at most four from $x$.

For a ternary width $b$ with $\beta^2\le b\le N/32$ use
one cell of [the original means](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
For any prescribed fine-grid origin, $Q_b^{\rm cell}$ has
twelve rows with blocks $b^{-2}R_x$ in that cell and zero
elsewhere. $R_x$ transports the adjoint color back to the
lower corner in descending ternary places, in increasing
coordinate order within each place on the outgoing path.
It includes the spin transition on the chosen lift. In particular
$Q_b^{\rm cell}(Q_b^{\rm cell})^\dagger=1_{12}$.
No extra blocking noise is in this row.

Use $\ell=1+\log\beta$. We test the weight of
$\beta^{-11/10}<|D|\le\beta^{-3/5}$ in these twelve rows,
averaged over the physical vacuum. The calculation must keep
the response of the operator to every changed link, the signs,
the zero modes and the denominator. Seek a separate technical
and scope review. The inverse at zero mass and a full estimate
of the ordinary surplus require additional control.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
