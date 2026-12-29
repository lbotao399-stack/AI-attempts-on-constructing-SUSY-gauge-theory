# Applying the microscopic threshold to the original sharp comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## 1. A strong mark with a smaller residual

Keep all physical assumptions, inequalities and choices of
[Setting §§2–4](../mass_gap_d01_paired_cell_sampling_20261229/setting.md)
and [Tilt §§1–3](../mass_gap_d01_paired_cell_sampling_20261229/tilt.md),
including the lower bounds on the plateau ratio and the delay
at each fixed order. In particular use the fitted massless
$SU(2)$ adjoint Majorana half-overlap at zero angle, periodic gauge
with trivial imposed center and four antiperiodic spin signs,
the actual collar and Wilson action, the original orientation,
positive exponent and selected couplings, energies and trajectory.
Use the [pinned November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, especially
pp. 190–193 and 954–955, as in
[Marked §§1–4](../mass_gap_d01_localized_overlap_energy_20261229/marked.md).
Take the cutoff first at fixed physical period, output and plateau.
Use $q=a/\beta_N$, $P_N$ a polynomial in $1+N$ at fixed order,
and $[Y]=\mathcal Z^{-1}\int Y\,d\mu$ on the original common
history **before** its vacuum Pfaffian. All estimates use one divisor.

Write $t$ for the bare threshold denoted by $\tau$ in Tilt,
$z$ for the coefficient with $z/\log(1/a)\to3/\pi^2$ as in
[Collision §3](../mass_gap_d01_paired_cell_sampling_20261229/collision.md).
For a prescribed set $D_0$ of at most $P_N$ positive bare faces
use instead
$$
              Z_{D_0}=\exp\left(.99z
                      \sum_{p\in D_0,\ r_p\ge64t} E_p\right).
$$
Tilt (1) still holds, as does
[Regions (1)](../mass_gap_d01_localized_overlap_energy_20261229/regions.md)
with this replacement. Here is the whole change at the input.
Use $1+\zeta_p(e^{.99zE_p}-1)$ on the indicated single owner
and only on such a strong face. The positive failure cost is
$E_p-b_f t r_p$ with $b_f<1/8$. Since $r_p\ge64t$,
$$
      E_p-b_f t r_p\ge(1-1/256)E_p\ge(.99+1/200)E_p .
$$
On other failures the original $3/4$ bound remains.
Hence at least $1/200$ of the full deficit remains on every
failed face after the insertion. With $m$ flags at least $m/4$
positive faces fail and the residual exponent is at least
$zmt^2/1600$. This still absorbs the $2^{24m}$ subset count
and the original fixed polynomial-in-$b_N$ losses per flag
after enlarging the delay. The input and each hit still have
the required $\exp(-cS_y^2)$ gain with a fixed positive $c$.
Ownership, square-zero products until the final subset sum,
anchoring before any integration and the count of roots in
Tilt and Regions are unchanged. Their subsequent inductions
require just this smallness, with no use of the old numerical
residual. In particular the mass distances of Tilt exclude all
neutral face labels.

For each site $x$ let $\mathcal B_x$ be the deterministic set of
faces meeting $B_{2R}(x)$ in lattice units, with $R\to\infty$ and
$tR^2=o(1)$. On this interval $R$ is polynomially bounded.
Set
$$
 S_0=168/25,\quad b_0=2+1/64,\qquad
 H_j=\left\{x:\sum_{p\in\mathcal B_x,\ r_p\ge64t}E_p\ge j S_0\right\}.
$$
Here $S_0<27/4$ and $.99\cdot3 S_0/\pi^2>b_0$, even with
$\pi\le22/7$. Thus a witness with threshold $j S_0$ can use
$a^{b_0 j} Z_{\mathcal B_x}$ as a pointwise majorant for its
indicator for all large $N$.

## 2. A direct application to complete heights

Consider the whole centered scalar words in
[Windows §§1–5](../mass_gap_d01_localized_overlap_energy_20261229/windows.md),
with their marked site measures replaced by $H_j$ above. Define
$d_c^{(j)}=\tfrac12\sum_{\tau=\pm}\operatorname{Tr}(E_{c,\tau}\mathbf1_{H_j})$,
including at zero. Say that height $c$ is selected at level $j$
if $d_c^{(j)}\ge\lambda_N$ with $\lambda_N^{-1}\le P_N$.
The bounds on the integrated sum of absolute whole coefficients are

| Low slots | Condition on participating low heights | Bound |
|---|---|---|
| 2 or 4 | At least one selected at level 1 | $P_N a^{1/128}$ |
| 6 | At least one selected at level 2 | $P_N a^{1/64}$ |
| 8 | Zero selected at level 2 and present, or at least two positive pairs selected at level 2 | $P_N a^{1/32}$ |

A positive pair counts half the slots of a single positive height
in a nonvanishing coefficient, with multiplicity. Indeed the
first-site identity of Windows (1) applies to arbitrary nonnegative
site weights. With Regions as above the selected complete source
of degree $d$ costs $P_N a^{b_0 j-d}$. Use Windows (3) for the
unselected factor of degree two and the vacuum for degree zero.
The splits of Windows §4 then cost
$(b_0-2)/2,(2b_0-4)/2,2b_0-4$ in the three rows, respectively.
Additional high spectators are allowed exactly as in
[Spectators §1](../mass_gap_d01_localized_overlap_energy_20261229/spectators.md)
with the auxiliary height threshold having $q$ divided by it
polynomially bounded. This also controls the replacement difference
on these tuples. The physical contacts are expanded first. A
removed slot cannot supply the required selection.

For the first row, for example, it suffices that a unit vector in
the participating low spaces has norm $\mu\ge(r/R)^{o(1)}$ on
$B_r(z_0)$ with $r=o(R)$, $r\ge1$, and $c_0 R\le A_0$ for the
whole low window. In fact [Concentration (3)](concentration.md)
puts the entire smaller ball in $H_1$ eventually. Positivity of
the trace on the sum of at most $M$ heights gives one
$d_c^{(1)}\ge\mu^2/(2M)$, an inverse polynomial. The same logic
works if $\mathcal B_x$ contains two disjoint contributing face
sets with this action bound for all $x$ in the small ball. For
that variant enlarge the deterministic witness radius by a
fixed or polynomial factor in advance, and use $H_2$. Only the
first vector needs to use the participating heights in the
six-slot application.

## 3. Several witnesses on physical lists

We give a version useful at arbitrary order. Use the notation
of [Collision §§1–4](../mass_gap_d01_paired_cell_sampling_20261229/collision.md).
In particular $P(I,\mathbf e)$ is the original nonnegative
complete-pair coefficient. The optional complete mark $I=f$
is the uncut comparison row with its actual multiplier.
Let $m\le M$ ordinary pairs be partitioned into blocks of sizes
$k_B$ separated **between blocks** by physical distance at least
$\rho$, $\rho^{-1}\le C_*$, with $C_*=P_N Y_N^C$,
$\log Y_N=o(u)$, $u=\lceil N^\theta\rceil$, $0<\theta<1$.
Set $J=\sum_B\lfloor k_B/2\rfloor$. In each block require
$\lfloor k_B/2\rfloor$ of its ordinary sites to lie in $H_1$
with **mutually disjoint** sets $\mathcal B_x$. Distinct blocks
have disjoint sets automatically, since $aR=o(\rho)$.
Then for $J\ge1$,
$$
        \left[q^m\sum_{\rm allowed\ lists}P(I,\mathbf e)\right]
                     \le C_* a^{1/128}.                             \tag{1}
$$
The sites within a block may otherwise coincide or have any
distance. A single $H_j$ witness as in Collision can likewise
replace $j$ disjoint ones, keeping disjointness of the sets used.

To verify (1), take the finite union over witness indices within
each block. For prescribed sites in each case use the deterministic
union of the witness face sets. The indicators cost
$a^{b_0J} Z_{D_0}$. There is no independent site count for a center.
For $I=f$ retain the squared distance in Collision (2) before
Tilt (1), adding the one physical label as in that proof.
The nearest-neighbor graph summation of Collision §4 costs at
most $C_* a^{-2J}$. Indeed ordinary mutual pairs surviving
the separation deletion are disjoint within blocks. Leaves
are summable and the mutual pair involving $f$, when present,
has exponent $4-4\varepsilon<4$. The final exponent is at least
$J/64-2\varepsilon(M+1)\ge1/128$ by the choice of $\varepsilon$
in Tilt. With $J=0$ keep [Packets (2)](../mass_gap_d01_paired_cell_sampling_20261229/packets.md)
including its gain for $f$.

The next [application](sampling.md) produces the witnesses from
the true low space while leaving the mark unfiltered.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
