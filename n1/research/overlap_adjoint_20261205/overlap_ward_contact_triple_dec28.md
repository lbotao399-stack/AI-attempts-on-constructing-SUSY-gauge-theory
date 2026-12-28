# Three direct hits in the completed source norms

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E08.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **69a9c3eab7700f10493b1e5977ad4121e30aac9e**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the signed extraction on the same original links. We estimate the scalar on the three designated labels, with the remaining coefficient still inside the integral. No assumption on decay of the high part of a square-summable test is made.

* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [WardLimits](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Count](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Profiles](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Admissible](overlap_spectrum_contacts_dec25.md)
  **6b9c4d70be4cd2e6ff8b459dddc512e49795dd6f**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [LocalBasis](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [CPairs](overlap_local_ward_curvature_pairs_dec28.md)
  **d822a111342b8fb3abadd5dc4c1e28337bb57624**.
* [Complement](overlap_ward_contact_measure_dec28.md)
  **cd905825f69e26e4fb99b9ab1ba9c2c936f52f3b**.
* [Incidence](overlap_absolute_incidence_dec27.md)
  **e70debad426b8097ac39889fa02a54cab85f3ee5**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Super](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Modulus](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Quantum](overlap_local_ward_coefficients_dec28.md)
  **5f5045f046215936ef2077bd1f3862057f91c112**.

Compare these two tests by /root/944_ward_scope
on the research branch of [#1070](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1070).
Their lower bounds are not needed for the estimates below.

* [concentrated rows](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/np-E08-unrestricted-deterministic-width-contact-obstruction-zero-total-hard-symbol-dec27.md)
  **7202a8d03f6581699ffea4ea824a6cca9ca5ecda**.
* [scope objection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/np-E08-2-current-original-scope-progress-and-genuine-completion-obstruction-dec27.md)
  **1515a970518ea8083873664c0a16a91a7009264f**.

## 1. A width sum without a logarithm

Let $a=a_N$ be the spacing, $d$ the period, $y=x_N$
the running parameter. Use the column $v$ of
Profiles (2) before its factor $a^{-1/2}$ or
$a^{1/2}$. Use site counting measure with pointwise
Euclidean spin and color norms, and write $\|\cdot\|_p$
for this counting norm. For a single ternary side
$h$ denote the part of the column by $v_h$. Use
$X$ for the root at that side and $w_{h,X}$ for
the weight with the site profile supremum absorbed.
Paths and seam signs have norm one. For $2<p<\infty$
disjointness at that width gives
$$
 \begin{aligned}
 \|v_h\|_p^p
    &\le h^{4-2p}\!
       \sum_{\substack{X\\\mathrm{roots\ at\ side}\ h}}
                    |w_{h,X}|^p,\\
 \|v_h\|_p
    &\le h^{4/p-2}
       \left(\sum_{\substack{X\\\mathrm{roots\ at\ side}\ h}}
                    |w_{h,X}|^2\right)^{1/2}.
 \end{aligned}
$$
The second follows by bounding $p-2$ powers
of each weight by its counting square norm.
For any lower side $H\ge1$, use the triangle
inequality and Cauchy–Schwarz in $h$ with
the first square budget in Schedule §5. Thus
$$
 \left\|\sum_{\substack{h\ge H\\\mathrm{ternary\ sides}}}
                       v_h\right\|_p
 \le\left(\sum_{\substack{h\ge H\\\mathrm{ternary\ sides}}}
                 h^{8/p-4}\right)^{1/2}
 \le\frac{H^{4/p-2}}{\sqrt{1-3^{8/p-4}}}.                           \tag{1}
$$
Both inequalities hold for the nonnegative
envelope made by using absolute weights at
every site before any width sum. At $p=\infty$
use the same proof with $4/p=0$. The constant
is $9/\sqrt{80}$. No independence of the
paths of different widths is used.

At $p=3$ the factor in (1) is
$H^{-2/3}/\sqrt{1-3^{-4/3}}$. For the two
extra grids the corresponding estimate
follows at their fixed sides from the same
cell bound. By Admissible §1 and Table §1 a
ray uses a site weight at most $C a^2$ and
a local column at most $C a^2(1+\sqrt y)$,
including the rank convention. With $(d/a)^4$
sites their respective counting cube norms
are at most $C_d a^{2/3}$ and
$C_d a^{2/3}(1+\sqrt y)$. These are bounded.
Fixed finite sums and the absolutely summable
Borel row costs of Schedule §5 use the triangle
inequality. Keep the second budget for common
noise, which never enters a direct hit.

## 2. The original scalar and its shifts

Use the stack $F$ of equation rows, ordinary
stack $V$, odd variables $\xi,\eta$ and charge
matrix $C$ of Near §1. Put
$e=C^{-1}(F^T\xi+\sqrt a\,V^T\eta)$.
Fix any three different labels, of which $j$
are ordinary. For the overlapping cubic term
of the sixth breaking, use **the coefficient
on these labels** of
$$
 -\frac{Z_N g_0^2}{4 h_N t_N}
  \sum_{\substack{o\\\mathrm{fine\ sites}}}
     \sigma(o) f(ao)\,\gamma^\nu e^i(o)\,
                e^T C(\mathcal X_{\nu i}(o)D)e .                   \tag{2}
$$
Here $\sigma$ is the common mask or one,
$f$ is the lifted spin test, $D$ the massless
half-overlap, $g_0$ the bare coupling, and
$h_N,t_N,Z_N$ the two slot units and current
factor of Modulus. Use the two tangent placements,
Euclidean Clifford action and invariant color
pairing of Super (9). The polarized coefficient
includes the six assignments in the written
order with their exterior signs. Formula (2)
follows from the last term of Near (6) just
as for Near (7), since both shifts have the
same sign in Near (2). The ordering into the
remaining list supplies its original shuffle.
The sign on the gauge equation is reversed.
Neither the central current nor a linear
force has a third shift.

For the two matrix entries in (2) write
$o+l,o+m$ for the sites in a common lift.
By the grouped chain bound of Incidence (3)
the supremum on the support of the measure
of the matrix block at those offsets is
at most
$$
          C\exp\big(-c(|l|+|m|)\big)                               \tag{3}
$$
using shortest displacements, with norms in
bond units. In fact a chain of $n$ blocks
reaching the two ends from the differentiated
link satisfies $|l|+|m|\le C(1+n)$.
Its uniform summed bound at a fixed root is
$C(1+n)^C e^{-c n}$ after retaining the
internal block cancellations. Sum the tail
beginning at the required length to get
(3). This also bounds any sum of the grouped
bounds at those offsets. It covers both
link placements.

For envelopes $v_1,v_2,v_3$ with the three
fine normalization factors removed, Hölder
at each pair of offsets gives
$$
 \sum_{\substack{o\\\mathrm{fine\ sites}}}
     v_1(o)v_2(o+l)v_3(o+m)
             \le \|v_1\|_3\|v_2\|_3\|v_3\|_3.                      \tag{4}
$$
The translations preserve counting measure
including across a seam. Include a weight
$(1+|l|+|m|)^r$, $r\ge0$ fixed, on each
summand for later use. Summing (3)–(4)
over offsets costs a constant depending
only on $r$ and the fixed stencil bounds.
With $\beta_N$ the top inverse coupling,
Modulus (3) gives
$$
  a^{j-3/2}\frac{Z_N g_0^2}{4h_Nt_N}
                    \le C\, a^{j-2}\beta_N^{-1/2}.
$$
Consequently the sum of the absolute
grouped terms in (2), for unit profiles,
is bounded by
$$
        C_r\,a^{j-2}\beta_N^{-1/2}
                 \|v_1\|_3\|v_2\|_3\|v_3\|_3.                      \tag{5}
$$
When the sum is restricted to
$\max(|l|,|m|)>R$, multiply the right side
by $C_r' e^{-c'R}$. This follows by keeping
half the exponent of (3) in the summation.
There is no factor for the number of widths,
for turns in a transport, or for a length
of a common suffix.

## 3. Local coefficients on the same complement

All three distinguished slots in (2) have
been consumed. By Near (1)–(2),(6) what
multiplies this term is precisely the original
coefficient on the complementary list, including
the mixed forms, ordinary fine half form and
births of those labels only, the output incidences,
and the very same links and gauge tests. Thus
Complement (1) proves (5) in variation on
that complement, with a constant depending
also on the list, period and retained level.
Apply the physical operators at fixed $t$
after taking its norm. For this bound on the
original inverse term the other sources are
untouched. It is unnecessary to bound the
complement after *restricting it* to a system
of partially exposed matching positions.

Here is a finite distributional reading of
this assertion. For the three consumed labels
allow a joint smooth multiplier of the root
$x=ao$ and their actual three fine positions,
as well as the other positions. The site data
of each row, even if discontinuous, remain
at the original sites throughout. At fixed
$x$ one position is $x$ and the other two
are $x+al,x+am$ in the order specified
by a given assignment. On the multiplier
alone replace these latter positions by
$x,x$, using the following orders:
$$
 \begin{array}{c|c|c}
 j &\text{terms retained at the common point}
       &\text{order of the required derivative}\\ \hline
 0 &\text{value and first derivatives}&2\\
 1 &\text{value}&1\\
 2,3&\text{none}&0
 \end{array}                                                       \tag{6}
$$
Explicitly the first derivative term is
$a l^\mu\partial_{2,\mu}+a m^\mu\partial_{3,\mu}$
on the joint multiplier at the common point,
where $2,3$ are the two displaced arguments
in this assignment. Use the Taylor formula
along the straight line connecting the two
tuples, transporting spin sections on the
lift. Outside the common chart use the tail
of (5) for $R$ a fixed positive fraction of
$d/a$, or the periodic lifts. The unassigned
part is bounded at $j=0,1$ by
$C a^{2-j}(1+|l|+|m|)^{2-j}$ on the stated
unit balls. At $j=2,3$ use one. By (5)
the variation of the remainder in (6) is
at most
$$
        C_{t,d,I}\beta_N^{-1/2}
                   \|v_1\|_3\|v_2\|_3\|v_3\|_3 .                  \tag{7}
$$
In (7) use $a\le1$. For mixed smooth
tests use separate derivatives through the
stated order with all remaining test data
held in their original test norms. Equivalently
take the joint order in WardLimits §3 with
the separate order increased to at least
two, and apply its absolutely summable
product expansion. For each fixed triple
of positions the complement bound is
independent of those positions. At a fixed
event level the physical multipliers there
can be included with that level's constant.
No Taylor argument has acted on a gauge
link, a path, a rank selection or the
coefficients of a deterministic row.

This is a local expansion of the scalar
on the three legs relative to their given
transports. Its coefficients are the exact
moments of (2) with weights $1$, $a l^\mu$,
$a m^\mu$ where required, before the
remaining integrations. In particular they
are scalar in the fermion variables on
these legs. They are functions of the
original links. Replacing them by their
vacuum means before attaching the complement
would require a further estimate.

## 4. What the completed prescription does

In the actual prescription we use all of
(2), including the remainder of (6).
For these three labels the factor at the
root in Near (3) equals $1-\eta_E(0)=0$,
where $\eta_E$ is its fixed near-diagonal
bump. Thus the total change on this term
is **minus** (2). Indeed hold the three
sites fixed and use the subset expansion
on those three labels first. With $\eta_i$
the three bump values,
$$
 \begin{aligned}
 &(1-\eta_1)(1-\eta_2)(1-\eta_3)-1\\
 &\qquad=-\eta_1-\eta_2-\eta_3
       +\eta_1\eta_2+\eta_1\eta_3+\eta_2\eta_3
       -\eta_1\eta_2\eta_3=-1 .
 \end{aligned}
$$
This equality holds as soon as *one*
$\eta_i=1$. All further factors multiply
zero on the completed side. In the inverse
of Near (5) the designated terms containing
all labels with bump one may survive.
Their sum with the other designations
restores (2), on the original complement,
by that inverse. The exterior shuffle
has already been included. For every
fixed event spacing $a_q$ the part outside
the simultaneous plateau of all three
sites costs at most
$$
      C_{q,t,d,I}\,a^{j-2}\beta_N^{-1/2}
          e^{-c a_q/a}\|v_1\|_3\|v_2\|_3\|v_3\|_3                 \tag{8}
$$
by (5). This goes to zero faster than
any prescribed power of $a$. The tests
can include the original rough mask.
There is no tail in the algebraic
cancellation itself.

In particular three tree widths at least
$H$ gain $H^{-2}$ in (5). Fixed positive
physical widths give $H\ge c/a$ and
recover the vanishing order of Incidence
(2). At side $h_0$ fixed in bonds and
a single selected site on each of three
rows of weight $2^{-k}$, the three
actual envelope norms instead have
product $2^{-3k}h_0^{-6}$. The allowed
size at $j=0$ is then
$$
               C a^{-2}\beta_N^{-1/2}\,2^{-3k}h_0^{-6}.
$$
This can grow along a sparse sequence.
Since the calculation at the root applies
to **each** placement, cross terms with
earlier widths and the full fixed infinite
row obey the same removal and restoration.
No uniform vanishing of the raw contact
is asserted. Neither the finite inverse
nor (7) requires a choice of a scale
where a transported prefix is short.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
