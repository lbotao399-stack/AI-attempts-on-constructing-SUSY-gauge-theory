# Positive readings for local elementary columns beside a Ward insertion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the inputs of the following estimates on the common real trajectory.

* [Square](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Mixed](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Adjoint](overlap_mixed_local_dec25.md)
  **ee580bd14008d212d859b2cb245fc6e5402b19e1**.
* [Equation](overlap_mixed_equation_dec25.md)
  **4a83a8df65cebcd6310bcd956844edea0a6ed042**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Sites](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Mask](overlap_equation_surface_dec27.md)
  **dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Operators](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Reading](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Substitution](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [LocalBasis](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.

## 1. The estimate

Use the fine spacing $a=a_N$, cutoff ratio
$M=a_0/a$, running parameter $y=x_N$, fixed
period $d$ and fixed output level $t$ of
Retained. Integrate over the original positive
link measure and all the draws $d\mu$, dividing
by the single vacuum $\mathcal Z$. At $t$
keep the entire exterior coefficient vector
in the centered convention and its Hilbert
norm. All estimates below are on this
**unaveraged** output under the integral.

Use a bounded number of original centered
letters $X$ of Operators at prescribed
coordinates, and $l$ further ordinary rows
of Local §1. Thus each such row has site
entries $a^{5/2}h_v^T$ with $h_v$ an equivariant
Borel column on a fixed stencil at the fine
site $v$. Include the sixteen choices of
LocalBasis and all the spin factors. The
envelope is $C(1+y)^C$. The deterministic
part can use arbitrary bounded site weights.
There is no separation among these rows or
from the prescribed coordinates.

Allow also a bounded number of the local
multiplications $e\zeta$ on the output,
where $\zeta$ is its source column,
$e=F C^{-1}B_t^T$ for the actual composed
column $B_t$, charge matrix $C$ and local
equation row $F$ with entries $a^{3/2}h_v^T$.
The local ordinary output contact has the
extra factor $a$. Include both kinds.
We require at least one local row or local
multiplication. Write $T$ for the resulting
output in the given order, with the output
multiplications outside the centered word.

The base estimates are
$$
 \frac1{\mathcal Z}\int\|T\|\,d\mu
 \le C_{\epsilon,t,d}a^{-\epsilon}
 \begin{cases}
     a^{4/5},& l=0,\\
     a^{9/5},& l=1,\\
     a^{2l/5},& l\ge2
 \end{cases}                                                       \tag{1}
$$
for each $\epsilon>0$. When there is just **one** prescribed
coordinate, at a fixed positive physical
distance from the supports of every local
row and multiplication, one may multiply
the right side of (1) by $a^{7/5}$.

Two additional versions of (1) will be used.
They need only the displayed powers, without
the odd-count improvement.

1. Insert in the centered word a single
   linear $U$ of Force §1 or the linear
   surface row of Mask (3), with its original
   coefficients. Its root support has fixed
   positive physical distance from the
   supports of the local rows and local
   multiplications. Multiply the right side
   of (1) by $M^{6/5}$. Use the truncations
   of Force §2. The removal error is at most
   $C_P a^P$ for every fixed $P>0$.
2. Instead, at any sufficiently late
   intermediate level $t<s<N$ insert $k$
   centered coordinates as in Mixed (1) in
   one connected cover of $n$ balls of radius $b_s$.
   Here $b_s=\lceil(\log x_s)^2\rceil$.
   When $l=0$ require the rows of the
   substitution $B_s$ on these $k$ coordinates
   to have support disjoint from the local
   equation or ordinary row used for the
   first multiplication. Use disjoint site
   supports also after taking all colors
   and the spin partners. There is **no**
   condition on the other prescribed fine
   coordinates. Multiply the right side by
   $e^{C_0 n}(h_s/D_0)^k$, with slot weight
   $h_s$ and the pre-ratio choice of $D_0$
   in Block §1. This $h_s$ has no relation
   to a local color column.

In both versions the displayed integral
can contain the modulus of any further
bounded multiplier of norm at most one
on the entire history. The deterministic
site weights must first be used to form
the indicated rows. The bound does not
place absolute values on their summands.

## 2. A multiplication with additional prescribed letters

Take definite chiralities by a finite
expansion. At $l>0$ bound every multiplication
by its pointwise operator norm at cost
$C_{\epsilon,t,d}a^{-\epsilon}$ in total
by Retained (7) and the counting norm,
as in Equation (2). At $l=0$ retain just
one, with the others estimated this way.
The ordinary version gives an extra $a$
which may be dropped. Use $I$ for all the
centered rows, including any rows at $s$
pulled back by $B_s$. For a sublist $A$
let $P_t(A)$ be the complete-line evaluation
of Block (2), using the signed pairs of
Square (1) on $A$ and the output at $t$.
Use $P_t(A;e)$ for the same evaluation
with the factor
$$
          \sigma(e\zeta)(e'\zeta),\qquad
                        e'=\bar e J_{\rm spin},
$$
where $\sigma$ is the chirality sign and
$J_{\rm spin}$ the spin matrix of Operators.
With $A^c=I\setminus A$ we have
$$
 \begin{split}
    P_t(A;e)&\ge0,\\
    \|(e\zeta)T_{I,t}\|&\le
     \sum_{\substack{A\subseteq I\\\mathrm{paired\ assignments}}}
       \left(\sqrt{P_t(A;e)P_t(A^c)}
                    +\sqrt{P_t(A)P_t(A^c;e)}\right).               \tag{2}
 \end{split}
$$
Here $T_{I,t}$ is the coefficient with no
output multiplication. This extension of
Local (7) uses no positivity of an
individual single-slot minor.

Indeed at each history choose an
orthonormal paired output frame starting
with $e/\|e\|$ and its partner, for $e\ne0$.
The squared norm on the left, divided by
$\|e\|^2$, keeps only coefficients without
the first coordinate. First restrict the exterior
output to all lines except the first. For
these coefficients the convolution argument
of Block (2) uses both complete-line sums
with that line absent. The other coefficients
which survive the multiplication contain
just the **partner** in the first line.
Add one prescribed centered row for this
partner in Square (1). For that row the
square identity sums the two singleton
choices, giving the two allocations of the
pair to either factor.


Thus with $P_0(A),P_1(A)$ the complete
sums omitting and using this line, the
bound before taking the square root uses
$$
 P_0(A)P_0(A^c)+P_1(A)P_0(A^c)+P_0(A)P_1(A^c)
 \le P_t(A)P_0(A^c)+P_0(A)P_t(A^c).
$$
All four sums here are nonnegative by Square.
Indeed summing the output lines other than
the first in this argument uses the proof of
Block (2) for that smaller output. Equivalently
one retains their actual single and double
occupations in the polarized square and then
drops the coincidence restrictions on the
two sums. We have
$P_t(A;e)=\|e\|^2P_0(A)$ by completing
the omitted line with its sign, just as
in Local (7). This proves (2), also for
$e=0$. It does not require a product of
independent histories or an inverse density.

To integrate a factor in (2) express its
extra pair at the fine end. Write
$f=F C^{-1}$ and $f'=\bar f J_{\rm spin}$.
It is the ordered insertion
$$
              \sigma(f'X^\dagger)(fX^\dagger)
$$
on the left of the centered pairs, by
Adjoint (1). Right multiplication reverses
the two rows. This holds also with the
additional even word in place of the ket
in that formula. If new centered pairs are
inserted at $s$, commute this pair through
them before the second insertion. On the
ket at $s$ its two rows are $fB_s^T,f'B_s^T$.
The specified disjointness makes every such
anticommutator zero. No commutation through
the other **fine** pairs is needed. We use
the assertion for arbitrary given history
and only subsequently integrate. Thus the
two raw adjoint directions can be pushed from
$N$ together with the other marked increments.

## 3. The positive integrals

Use Cauchy–Schwarz in $d\mu$ on the two
factors of (2), or of Block (2) when no
multiplication is retained. In each factor
enlarge the prescribed coordinate pairs at
the fine end and those at $s$ to the sums
over their colors. This is permitted also
in the factor with $e$, by the omitted-line
proof just given, at the actual values of
all the other rows. In particular, after
the enlargement every local direction used
in the estimate below is still a singlet.
Repeated coordinates in a centered subword
give zero, and overlapping stencils are
allowed.

Use the sums of Local §§2–4, six derivatives
and two moments, and let $H_r=a_r/a$.
We give the radii and root counts for
each positive integral. The two letters
implementing any selected ordinary row
and its partner use separate polarized
directions.

* With $l\ge2$ give each ordinary direction
  radius $a^{-2/5}$. For $l=1$ use
  $a^{-9/5}$ per direction.
* With $l=0$ the pair implementing the
  single retained multiplication has radius
  $a^{-4/5}$ on each of its two directions.
* For the optional linear insertion use
  the row divided by $M^{6/5}$ and its
  partner at radius one.

Here "per direction" refers to the formal
odd variables. An unselected row makes
no contribution in a factor. A single
row and partner have the same chirality,
including after splitting $U$ into its
two input chiralities. At this point we
can use the common first-step bound $Q$
of Local §2, enlarged by fixed powers so
$\log Q/\log M\to0$, also on the linear
insertion. To check the latter assertion,
the site estimate of Force §2 times
$M^{-6/5}$ is
$C_\delta e^{C_\delta y^\delta}M^{-7/10}$
for any $0<\delta<1$. The support sums
and allowed masks on two such inputs
are those of Force §3 and Mask §4,
including the two truncated factors
on a shared failed group. The fixed local
stencils are held on the union of their
arguments as in Local §2, with the same
value bounds on frozen arguments. Use
that calculation also for a joint vertex.
The extra assignment and moment powers on
the finitely many raw ends fit in $Q$.
An ordered contraction between the
two adjoints and the other raw letters
uses the order of Adjoint §2. Only the
fixed number of fine letters needs these
extra list choices. We make no derivative
estimate on a polar or frame function.

Initially leave out all prescribed
coordinates, including those at $s$.
At level $r$ a connected increment with
$j\ge1$ directions has per-anchor cost
at most
$$
       Q^{2j-1} H_r^{3j/5}
               \prod_{\substack{i\\\mathrm{directions}}} a^{d_i},
 \qquad
 d_i=\begin{cases}
   21/10 &\text{ordinary with }l\ge2,\\
   7/10 &\text{otherwise}.
 \end{cases}                                                       \tag{3}
$$
Only in this estimate $d_i$ denotes the
remaining site power. Include an extracted
scalar on its exit step only. This follows
at the first step from the preceding raw
estimates. At subsequent steps the single
occurrence in the odd and even cases costs
at most $L^{3/5}/2$ and $L^{6/5}/2$
respectively by Local (4), with step ratio
$L$. In the even case $j\ge2$. At two or
more distinct occurrences use Products (7)
with the stated restriction of orders.
For $p$ inputs the product costs at most
$Q^{2j-p}$ times the indicated site powers
and the previous mesh factor. The spare
$Q^{p-1}$ pays the scale polynomial, the
fixed partition count and a factor two on
every such step by the choice of $Q$.
Hence (3) follows by induction, also with
a fixed extra output cover reserve as in
Mixed. At the last level all these sums
per anchor tend to zero since
$H_r\le C_t/a$. Their hits, including the
choice of any site of the cover, are bounded
by $a^{1/11}$ for sufficiently large $N$.
Here any polynomial in $1+b_r$ and any
fixed power of $Q$ fit into the difference
$1/10-1/11$ in the exponent.

To sum the **numbers** already extracted
there are three possibilities.

1. Pure ordinary directions at $l\ge2$
   first yield a scalar at degree at least
   two. Their total cost is bounded by
   $$
    C_{d,l} Q^{C_l}a^{1/5}
        \sum_{\substack{t\le r<N\\\mathrm{steps}}} H_r^{-14/5}.
   $$
   Indeed two factors in (3) cost
   $a^{21/5}H_r^{6/5}$ and the count is
   $(d/a)^4H_r^{-4}$. Any further factors
   cost at most one apart from the stated
   power of $Q$.
2. A single ordinary row at $l=1$ has
   no such number, since its first degree
   is odd and the pair has charge two
   modulo four. The same argument holds
   for the two adjoint directions at $l=0$
   and for the pair of $U$ alone.
3. An extracted scalar using both $U$ and
   local directions has an extra factor
   $C e^{-c m_r/b_r}$ in (3), where
   $m_r=a_0/a_r$. Indeed before removing
   that scalar the support includes the
   iterated parents of the two positions
   by Marks §3 and Products §4. Their
   distance is at least $c m_r-2$ at
   the fixed physical margin. Spend one
   spare cover unit, also on the first
   step, keeping the root of a truncated
   chain. Then
   $$
    \sum_{\substack{t\le r<N\\\mathrm{steps}}}
                     (d/a_r)^4 e^{-c m_r/b_r}\le C_{t,d}.
   $$
   This follows from $m_{r+1}\ge3m_r$ and
   $b_r\le C(1+\log(2+\log m_r))^2$.
   The factors in (3) are bounded. This
   argument does not assume a charge
   prohibition for the mixed list.

Thus scalar exponentiation at these radii
costs at most a constant. Only nonscalar
increments enter each succeeding integration.


## 4. The prescribed pairs and the cut

Now add the prescribed coordinate pairs
at the fine end. Give each its own
commuting square-zero variable at radius
$Q_0^{-1}$, with $Q_0$ a sufficiently
large fixed power of $Q$ times a fixed
constant. Include powers of $1+y$ in $Q$
if necessary. For all increments using
such a variable take the **total** sum
over anchors. By the distinguished
occurrence bound in Local §2 the first
sum is at most $y^{-8}$ after increasing
$Q_0$. At each later step the linear
multiplier for one occurrence in this
sum is at most $1/4$, including an
extracted scalar, by Local (4), also
for an odd occurrence by the same
no-child estimate $C_jL^{-7/2}$ of
that section. For the nonlinear terms
root at one distinguished occurrence
and use the sum just estimated and
the hit after (3) for the rest. The
multiplier is at most $1/4$ by Step
(3)–(4), at the chosen late thresholds.
This is Local (9) with the additional
directions and their pure numbers kept
outside. Thus the distinguished sum
contracts at least by $1/2$ after
extraction and all such numbers have
bounded total.

For the insertion at $s$ use **one**
additional variable for the product
of all selected pairs there. If it
has $k'$ raw letters use Mixed (3),
which gives at unit radius
$$
           p_{s-1}e^{C_0 n}
                       (h_s/(4D_0))^{k'}                            \tag{4}
$$
through its first push. Here $p_{s-1}$
is the scale polynomial of Block.
The proof still holds with the old
increments present. Their added hit
is at most $y^{-8}+a^{1/11}$, including
those carrying the fine coordinates.
This is sufficient in each of the three
rooted series of Block §2 by Step (4).
The prior letters are now in the two
ordinary lists of the exponent and
packing, with distinct formal slots.
Thus the new input uses exactly the
three-list estimate Block (4). Older
scalar numbers remain outside. This
uses the hit of (3), **not** its sum
over all anchors at $s$. Take radius
$y^{-8}$ divided by (4) on the new
variable. The resulting total stays
within $2y^{-8}$ and contracts through
$t$ as just proved. If $k'=0$ omit
the variable. Summation at fixed $t,d$,
restoration and the complete-line
evaluation cost a constant at these
radii, by Local §4 and Retained §4.

Undo the radii in the two complementary
assignments and take the square roots.
Each ordinary row has supplied two
directions in just one factor. So has
the extra multiplication in each
summand of (2) and, if used, the row
$U/M^{6/5}$. This gives the powers of
(1) and the asserted cost for $U$.
The prescribed fine radii cost only a
fixed power of $Q_0$. In the cut version
the two $k'$ add to $2k$. The allowance
in (4) pays $2^k$ assignments, also
when one factor has none of these
letters. The other losses fit into
$C_{\epsilon,t,d}a^{-\epsilon}$
by Step (3)–(4). The tails of Force
may be paid by expanding all additional
fine rows by site, with polynomial
cost in $M$, using Force (3) and the
following estimates of its §2. This
proves (1) in the stated versions.

For the additional assertion about a
**single** separated prescribed coordinate
omit $U$ and the cut. In the positive
factor carrying its pair follow that
variable until the first connected
occurrence also using local directions.
Before this event its charge two forbids
a scalar. By Retained (3) its total at
level $r$ is bounded by $C Q^C H_r^{-3+10^{-9}}$.
A contribution reaching $t$ without an
event therefore costs $C_{t,d}Q^C a^{3-10^{-9}}$.
At a first joint step $r+1\to r$ keep
the parent support of the pair and of the
local direction as in §3, including on
extracted numbers. Root at the pair,
paying for the other occurrences by
their hits. The total of these outputs
over the possible first steps is at most
$$
 C Q^C
       \sum_{\substack{t\le r<N\\\mathrm{steps}}}
           H_r^{-3+10^{-9}}e^{-c m_r/b_r}
 \le C'_{t,d} Q^C M^{-3+10^{-9}}.                                 \tag{5}
$$
Here the one-step loss from $H_{r+1}$
in place of $H_r$ fits into $Q$.
At the first raw step the distinguished
bound with the same support applies
directly. Subsequent contractions of
this sum and multiplication by any
earlier numerical factors have bounded
cost as above. Its square root implies
the extra $a^{7/5}$ after absorbing the
powers of $Q$. Only the factor carrying
the prescribed pair was estimated by (5).
In particular for (2) this includes the
allocation in which **both** this pair
and the two adjoints are in that factor.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
