# Adjoint overlap on tilted graphs and physical rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14, D01, D04–D08
and D10. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Output [adjoint overlap](./).
Input main **50ce022bd174de637888b89e33601ed3b4c982b5**,
map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
Earlier overlap inputs in this packet use that main.

## 1. What needs to be bounded

The [box rows](overlap_thermal_boxes_rows_dec23.md),
blob **1a571264b7e3b2d6ccd7e7d34156c7b0039cd612**, have long
terminal time intervals on nested grids. The [graph comparison](overlap_thermal_boxes_slabs_dec23.md),
blob **dadc6fd1cae20e66438d32f4b2e4da8651dd6cfd**, concerns
straight lattice directions. Rotating a polygon changes the
number of axial runs needed to represent its edges. Moving
an anchor can reverse the direction of the last time interval.
Prove the infrared and mixed estimates on these paths and
extend the source family to general physical angles. Check
the actual odd reflection and strict lattice support, then
compute the reflected rank. Require separate internal technical
and scope review.

## 2. Unchanged action and source convention

Keep [the original smooth gauge law, charge and seam](overlap_thermal_rows_target_dec23.md),
blob **59e8a561bb12c6d94d86b729ec840b5f7800ff8b**, and
[box pressure (1)](overlap_thermal_boxes_pressure_dec23.md),
blob **681984e1395e9c77b0456c6ec167b14705ea6397**,
$$
  a=(32\cdot3^j)^{-1},\quad N=32\cdot3^i,\quad i\ge j,\qquad
  \beta=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8},
  \qquad a\beta^{-1/10}\le m\le1 .
$$
Here $\xi$ is the same allowed fixed coupling parameter.
The Majorana exponent is $+\lambda^T C D_m\lambda/2$,
$$
 D=(1+\Gamma\,\mathrm{sign}(H))/2,\qquad
 D_m=m+(1-m)D,\qquad d\mathbb P_m=p_m\,d\mu_\beta/Z_m .
$$
The spin seam is antiperiodic in time only. The Wilson sign
gap $H^2\ge1/2$ on the support and the
[November polarity and half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**, give
$D^\dagger D=DD^\dagger=\operatorname{Re}D$ and
$|D_m|^2=m^2+(1-m^2)|D|^2$. The charge and orientation
are those of [the original measure](measure_and_chiral.md).
In particular $p_m=|\det D_m|^{1/2}$, and the positive mass
is common to probes, action and denominator.

The input from [path geometry §§1, 2 and 4](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
is just an elementary statement about paths of bonds in a
four-dimensional grid, blob **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**
at **c0582af7e68f402a713bd7153aed1f82ac9fcfb0**.
Use the physical spacing above, $M=\lceil a^{-1/4}\rceil$,
$\eta=1/M$ and a common compact lift. Time zero in physical
units is at the link plane. Take every fixed point and its
rounding, every tick on an affine line and every moving
segment from anchor $Y$ to fine physical position $X$ exactly
as there. Thus each segment used for a gluino is divided
into $M$ steps, rounded coordinatewise and run in signed
$x,y,z,t$ order in each step. Graph edges use the common
tick paths and endpoint connectors, with exact cancellation
on subdivision. Use a fixed finite set of anchors and a
finite graph at a time. The box containing the lift, enlarged
as in box rows §1, must fit eventually. This holds in
particular whenever $i-j\to\infty$.

For each bond the original overlap transport at insertion
is the real orthogonal adjoint of the fundamental SU(2) link
or its inverse, times the spin sign. It commutes with the
spin charge. Thus the path lengths, occurrences and signed
cancellations in geometry apply literally, including after
reversing a path. All bonds occur in the original fine
variables. No Wilson probability, transfer argument or
spectral hypothesis for Wilson fermions is used. The actual
ternary blocking of the density remains unchanged.

At fine site $x$ and physical position $X$ take the column
$v(x)=a^2R_x^T f(X)$ with $R_x$ the signed transport to
the chosen anchor and $f$ a compact test of bounded $C^1$
norm. Use the odd equation and ordinary fields
$a^{-1/2}v^T D_m\lambda$ and $a^{1/2}v^T\lambda$,
including both chiralities. Retain the [negative equation
correction and ordered exponential (2)](overlap_thermal_rows_series_dec23.md),
blob **3c1964e0d8b837825adc51bc7390bbe08e24f34f**.
With odd tags on the left, the mixed entry in source order
is $v_i^T C^{-1}v_{j'}$, and the ordinary entry is
$a v_i^T D_m^{-1}C^{-1}v_{j'}$. Both field contractions
have the opposite sign. There is no equation–equation entry
after the common correction. The correction does not
remove any contribution between ordinary rows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
