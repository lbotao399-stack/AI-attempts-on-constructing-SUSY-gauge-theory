# An extra microscopic line beside a measured ordinary row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **32706cb18aa7ce442452902a3837b5411ed6860d**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Common (1)–(3)](overlap_schedule_common_dec26.md),
blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
on the increasing schedule, at each fixed selected period
$d=3^i$ after its onset. All heights are on the same
original matrix, before auxiliary transfer.
All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Interval §§1–2](overlap_window_interval_dec28.md)
  **813d57fed03586e065210e45446d9dc5c73369c2**.
* [Probe (1)–(4)](overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Variation (1) and §4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local (1)–(5) and §§2, 4](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Ordinary (1)–(4)](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Passage §§1–3, (6)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Table §1](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Stencil (1)](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Paths §1](overlap_spectrum_paths_dec25.md)
  **91293c030551f52a8dd0dda1db1b60f580dabc15**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Square (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Rows §1](overlap_spectrum_rows_dec25.md)
  **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
* [Joint (1)–(2)](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.

## 1. The two readings

Work with the candidates of Interval §1. Use $s,d,a$,
$[\,\cdot\,],P_s,\mathcal W_s,S_s,P_N,\varepsilon_N$
as in Probe. Use the elementary ordinary rows of Table §1
and Ordinary §1. In the following $f=\sqrt a\,v^T$ is the
microscopic part of one such row in one chirality. Include
the actual seam signs. Keep independent births out of $f$.
The deterministic data use the bounds there, including both
budgets where applicable, before the contractions on measured
graphs. We claim
$$
 \begin{aligned}
 \|f\|&\le \sqrt a\,P_N
                        &&\text{on every history},\\
 [P_s(f)]&\le C a^{1/1000},&
       a\sum_e[P_s(f,e)]&\le C a^{1/2},\\
 S_s(f)&\le\varepsilon_N .
 \end{aligned}                                                     \tag{1}
$$
In the middle line $e$ runs over all microscopic lines
of **both** chiralities, as in Probe. The bounds on
stencils, degree, profiles, lifts and the number of fixed
extra families can enter the constants.

The first bound uses disjoint cells at a width and
Cauchy–Schwarz in the at most $1+\log_3(d/a)$ widths.
The individual ray and local data cost at most
$C_d(1+x_N)^C$ before $\sqrt a$ by the $a^2$ site
weight. Both $\log(d/a)$ and $x_N$ are $O(1+N)$
on this interval. For the first complete reading
apply Ordinary (1) to the two rows $f,\bar f J_{\rm spin}$
and use the complete-line evaluation at $s$, of norm
$2^{3V_s}$. After the other reading is proved, Probe
(1), (4) give the last line, since each positive power
of $a$ is rapid in $N$ here.

We give the details for the other reading. The
$\mathcal W_s$ norm in (1) through $S_s$ is on the
**whole ket**. The signed integral used to estimate
a positive reading cannot be multiplied in advance
by an arbitrary bounded gauge observation.

## 2. A diagonal estimate

In this note $R_k=L^{N-k}=a_k/a$, $s\le k\le N$.
Let $Q_*$ be a bound as in Local (5), increased by
fixed powers and fixed constants as needed. In particular
$\log Q_*=o(\log(1/a))$. The changes below only require
finitely many more one-step constants at fixed $J$.
Use Local §2 with six derivatives and two moments,
including its multilinear statement from Stencil.
All calculations are on fixed coefficients at zero
in separate formal labels. An input norm bound can
grow without requiring a disk of fixed radius for
that input.

For a chiral unit row $g_y$ supported at one site
$y$, even if chosen on the links, we have
$$
             \sum_e[P_s(g_y,e)]\le C Q_*^C a^{-6/5}.               \tag{2}
$$
In fact, for fixed $e$ the complete reading is a
nonnegative Hermitian form in $g_y$ by Square and
the polarization in Rows, summed over the complete
output subsets. Its trace on that site equals twice
the sum over the three coordinate lines there.
Interchanging a unit coordinate and its partner
and negating the former in the pair preserves the
signed reading. Thus trace domination replaces
$g_y$ by the color sum of signed coordinate pairs.
Use also the color sum of $e$ in each chirality.

This gives two even labels. One signed bilinear
is fixed at $y$ and the other is summed over all
sites with coefficient one. The latter alone has
per-anchor cost at level $k$ at most
$Q_* R_k^{6/5}$, by Local (4) with the child count.
The former alone has total cost over anchors at most
$Q_*$ by the same estimate without that count. No
single scalar is extracted since each has charge
two modulo four. For the joint increment the
total cost including a newly extracted scalar is
at most $Q_*^3 R_k^{6/5}$. Indeed the first step
uses the distinguished label version of Stencil (1).
At further steps the old joint increment costs
a factor at most $1/4$. In the product of two
single increments sum the fixed type over anchors
and use the per-anchor norm for the other. The
one spare $Q_*$ pays at least twice the one-step
nonlinear constant including all scale polynomials.
Scalars already extracted stay outside the next step.
The geometric sum of the joint scalar bounds costs
$C Q_*^3 R_s^{6/5}$. At $s$ the product of the
single increments costs at most $V_s Q_*^2 R_s^{6/5}$.
Evaluation with the complete-line row and the
unmarked bound of Variation §4 gives (2), since
$a_s$ is fixed. The argument includes $x=y$ for
the summed site $x$. There is no exclusion of a
repeated line.

## 3. Transported rows

Use a single root first, and write
$f=\sqrt a\sum_y c_y g_y$, where the spin and
color data of $g_y$ have length at most one and
use the actual path from that root. Suppose
$\sum_y |c_y|^2\le1$. Polarize the **whole** second
reading of (1) in the two occurrences of the row.
With $D_*=\lceil a^{-1/20}\rceil$ and the periodic
maximum distance $\rho$, the part with
$\rho(y,z)\le 100D_*$ has absolute value at most
$$
       C a^2 Q_*^C a^{-6/5} D_*^4
                               \le C' Q_*^C a^{3/5}.              \tag{3}
$$
This uses Cauchy–Schwarz for the form summed
and integrated in (2), then
$2|c_y c_z|\le |c_y|^2+|c_z|^2$. The two factors
of $a$ are the one in front of the line sum and
the one supplied by $f$ and its partner.

For $\rho(y,z)>100D_*$ use the two stretches of
Paths §1 on the longer path. The tree and the
other two grid prescriptions, as well as the
rounded rays, are monotone on the stated lifts.
The length comparison uses the sum distance to
the common root, equal to the path length since
each coordinate span is at most half a period.
Even a change of sign of a coordinate direction
between paths is allowed. The stretches between
$D_*,2D_*$ and $5D_*,6D_*$ steps back miss the
other path and are separated from each other by
at least $3D_*/4$ up to endpoint rounding.
One of them therefore misses the additional site
$x$ by at least $D_*/4$ up to rounding.
Apply Passage (6) on this stretch with four
original letters at $y,z,x,x$ and $u=4$ in
its segment count. Use a single adjoint entry
there, leaving all the other entries off the
selected links. The test on the ket is still the
complete-line row. The estimate is $C a^{32}$
on each signed integral with the two unit rows,
uniformly also for the same chirality of $e$.
Summing the sites, colors and weights costs at
most $C a^2(d/a)^8$, since $\sum_y|c_y|\le(d/a)^2$.

At a given width independent rotations at the
fine sites give zero for unequal roots. This is
Ordinary §3 with the extra signed color sum at
$x$. That sum is invariant even when $x$ is a
root or lies on a path, and all output arguments
are taken in the invariant complete-line reading.
The fixed-width estimate thus uses the sum of
**squares** of the root budgets. Cauchy–Schwarz
in widths for the integrated positive form
costs at most $1+\log_3(d/a)$. Fixed extra
families and anchors use the same estimate with
their own counting bounds. In particular it
allows a single endpoint and a path of length
zero. Together the bounds give $C a^{1/2}$ for
the weighted reading on transported rows at
sufficiently late cutoffs.

## 4. Local rows

For $f$ with site entries $a^{5/2}h_v^T$ of
Local §1 use the two odd directions for that row
and its partner. Give the signed color sum of $e$
over all sites coefficient one again. For $p=0,1,2$
odd inputs and $q=0,1$ summed even inputs, $p+q>0$,
the per-anchor bound for the increment including
its new scalar is
$$
       Q_*^{2(p+q)-1} a^{5p/2} R_k^{(3/5)(p+2q)} .                  \tag{4}
$$
At the first step hold the actual local arguments
as in Local §2. The separate factors are $a^{5/2}$
per odd input and one for the bilinear. Overlapping
stencils, equal sites and coincident slots use the
same estimate. The odd linear bound in Local (4)
uses at most half of the next envelope, as does
the even bound since $p+2q\ge2$ in even parity.
In a partition into $b\ge2$ marked inputs the
powers of $a,R_k$ add and there are $b-1$ spare
powers of $Q_*$. Choose $Q_*$ to absorb twice the
sum of all the finitely many nonlinear constants
at a step. This proves (4) by induction.

Only $(p,q)=(2,1)$ can have a scalar, by parity
and the charge of a same-chirality pair. Its
total extracted cost is bounded by
$$
       Q_*^5 d^4 a\sum_{k=s}^{N-1} R_k^{-8/5}
                                      \le C Q_*^5 a .             \tag{5}
$$
Here we used the actual anchor count
$(d/a)^4 R_k^{-4}$. At $s$ all products of
remaining increments of this total degree
cost at most $C Q_*^5 a^5 R_s^{12/5}$, with
$V_s$ fixed. Thus the unweighted sum over $e$
is bounded by $C Q_*^5 a$ upon the same complete
evaluation as in §2. This applies in particular to
the clover, polar and frame columns with the rank
conventions of Table. Multiplying by $a$ and
combining with the preceding sector by positivity
proves (1) for a general measured row.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
