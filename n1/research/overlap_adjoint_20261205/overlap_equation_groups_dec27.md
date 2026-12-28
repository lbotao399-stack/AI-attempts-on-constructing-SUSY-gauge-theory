# Two odd groups of microscopic coordinates on the same history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Pairs (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Sizes (1)–(2)](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Charge §3](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Odd (1)–(3)](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Force §2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits (1)–(6)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Release §§1, 4](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Saturation §1](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.

## 1. Stopping while the two lists are separate

Use Retained §1 with period $d$ and observation level $t$
fixed, spacing $a=a_N$, $M=a_0/a$, $y=x_N$ and
$H_s=M_{s,N}=a_s/a$ at an intermediate level $s$.
Keep the entire exterior output at $t$. Let $I$ be the
ordered list of a bounded number of original centered
coordinates. Partition its **positions** into two odd
lists $I_1,I_2$ in their induced order. Use the minimum
periodic maximum distance between their sites in fine
units, plus one, capped at $H_t$, and denote it by $D$.
There is no distance condition within a list.

With $T_{I,t}$ the original substituted coefficient,
$d\mu$ the positive gauge and history measure and
$\mathcal Z$ the original vacuum of Retained, for
$\varepsilon=10^{-9}$ one has
$$
 \boxed{\displaystyle
 \mathcal Z^{-1}\int\|T_{I,t}\|\,d\mu
       \le C_{t,d,I}\, y^C D^{-3+\varepsilon}.}                  \tag{1}
$$
The constants are uniform in the coordinates at fixed
list lengths. Any scalar multiplier of modulus at most
one can be included under this norm. Two adjacent
letters within the first list can thus cost no distance
power at all without losing the power between lists.

In Pairs (2) take multiplier one. In each positive
factor sum the colors of each chosen complete line
as in Odd §1. Both factors still use the full output
evaluation. Each chosen microscopic position now gives
one singlet pair of charge two modulo four, regardless
of chirality. Keep the square-zero label of each such
position. Use Retained §§2–4 with every length zero,
radius $y^{-\varepsilon}$ per label and no events. Put
$\lambda=3-\varepsilon$.

Choose the coarsest $s\ge t$ with $y^2 H_s\le D$.
If this set is empty or only the unblocked level $N$
is available, $D\le y^2 L_N$ for the last ratio
$L_N=a_{N-1}/a_N$, and Retained (1) suffices.
Otherwise
$$
                D/(y^2 L_N) \le H_s\le D/y^2,                    \tag{2}
$$
by maximality and Step. In particular $s>t$ at large
$y$. At each level $l$ reached through $s$ a support
with a label from each list has cover size
$$
          n\ge c D/(H_l b_N)\ge c y^2/b_N,\qquad
                        b_N=\lceil(\log y)^2\rceil .              \tag{3}
$$
Indeed by Sizes §2 both iterated parents are on that
support, also on the step extracting a number. The
embedded parent displacements are bounded by $C H_l$
in fine units. A connected cover of $n$ balls spans
at most $C n b_N$ sites in level-$l$ distance, including
across the seam. This proves (3). A previously extracted
number keeps its own level for this calculation.

Here is the use of the two charges at the cut. In
one positive factor, for each remaining increment at
$s$ and **each** scalar summand extracted down to and
including $s$, count how many of $I_1,I_2$ occur on
it with odd multiplicity. Give the entry one power
of a commuting variable per such list. Use radius
$H_s^\lambda$ for this variable. This merely grades
the expansion at this cut, with value one restoring it.
Label sets and the output tensor with all its components
are kept together.

* An increment with a single such power costs at most
  its share of Retained (5) times $H_s^\lambda$. The
  sum per label stays at most $y^{-4\varepsilon/5}$.
  A scalar with just one power is zero by Sizes §2
  and Charge, since its total charge is two.
* Two powers on the same entry require both lists.
  Take the fixed output exponent $A>2$ of Retained
  (3) and spend $A-2$ on (3) here, on the producing
  step, leaving exponent two. The factor
  $H_s^{2\lambda}\exp(-c(A-2)y^2/b_N)$ is at most
  one for large $y$ since $\log M$ is affine in $y$.
  This applies even to a mixed scalar extracted on
  an earlier step. Entries with no power keep their
  original estimate.

For the scalar sum use the convergent bound from
Retained (5) with all lengths zero,
$\sum_{\substack{s\le l<N\\\mathrm{levels}}}H_l^{-\lambda}
\le\sum_{\substack{j\ge1\\\mathrm{steps}}}3^{-j\lambda}$.
At the cut the graded increment hit is still below
$y^{-\varepsilon/2}$ for a fixed list. Continue through
$t$ with this radius held fixed. Retained (3) applies
with the same estimate, by submultiplicativity of
the absolute coefficient sum in the extra variable.
Only finitely many powers occur since each uses a
label, and short scalar zeros and the charge of each
tensor are preserved. Previous scalar exponentials
stay outside these steps. Retained §4 bounds the final
absolute sums in the two positive integrals in vacuum
units, with the same cost of the unmarked scalar
and of the output row $2^{3V_t}$, where $V_t$ is the
number of sites at $t$.

In the full coefficient, each assignment $A\subset I$
in Pairs has at least
$$
       (|A\cap I_1|\bmod 2)+(|A\cap I_2|\bmod 2)
$$
powers in that factor. Indeed the disjoint label sets
in its monomial at the cut partition $A$, including
the sets of scalar terms. In the complementary factor
the same lower bound uses $I\setminus A$. For each
list the two parities sum to one. Division by the
radii and the square root in Pairs therefore cost
$$
                 y^{\varepsilon |I|/2} H_s^{-\lambda}.
$$
The number of assignments is at most $2^{|I|}$.
Equation (2) and Step give (1). This argument keeps
the prescribed top exterior coefficients at every
rank as in Saturation. It requires no inverse on a
kernel line.

## 2. Summing one original Ward row

Use the normalized insertion $U$ of Release §1 at
the microscopic start, including the full gauge
equation or the sixth breaking term. For the moment
use the two truncations of Force §2. Write $T_{U;I,t}$
for this insertion and $I$ further centered coordinates
in their given order, with no direct contractions
between the two lists. For a bounded count and
every $\epsilon>0$,
$$
 \boxed{\displaystyle
 \mathcal Z^{-1}\int\|T_{U;I,t}\|\,d\mu
  \le C_{\epsilon,t,d,I}
  \begin{cases}
     M^{3/2+10^{-6}+\epsilon},& |I|\ \mathrm{odd},\\
     M^{3+10^{-6}+\epsilon},  & |I|\ \mathrm{even}.
  \end{cases}}                                                     \tag{4}
$$
In fact the same bounds sum the norms separately
on the expanded terms of the truncated row. A bounded
link or history multiplier may be chosen on each such
term. This includes all the measured paths.

At a specified root $o$ the absolute sum of the
coefficients of the one- and three-slot terms is at
most $C_\epsilon M^{1/2+\epsilon}$ by Force §2,
Hits §2 and Release §4. The slots are within $C(1+y)^2$
of $o$ in fine units. Use a smaller loss first.
For $|I|$ even the total list is odd, so Odd (3)
gives $M^{-3/2+10^{-6}}$ and the root count is at
most $C_d M^4$. For $|I|$ odd, use (1) with the
Ward slots as one group and $I$ as the other.
Within twice the displacement bound of $I$ there
are at most $C_I(1+y)^8$ roots. At larger periodic
distance $j$ from the sites of $I$, $D$ is at least
$c\min(j,H_t)$ and the shell contains at most
$C_I(1+j)^3$ roots. Thus the summed distance factor
is at most
$$
 C_{I,d}\left((1+y)^8+
    \sum_{\substack{1\le j\le H_t\\\mathrm{distance\ shells}}}
                      j^\varepsilon
        +M^4 H_t^{-3+\varepsilon}\right)
 \le C_{t,d,I}\big((1+y)^8+M^{1+\varepsilon}\big).
$$
This proves (4). Force §2 and Release §4 remove the
tails with error $C e^{-c y^2}$ even after any fixed
power of $M$ in positions and coefficients. In
particular the bound holds on the original insertion,
on either allowed restriction at the root, and on
each charge. It uses no positive complete-line formula
for the cubic row as a single letter.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
