# Gauge averages at every shrinking width beside a microscopic Ward insertion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the real gauge history of November §§7.1, 118–120 and the full conditional sampling of the following estimates.

* [Gauge](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Release](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Mixed](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Flags](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Widths](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Graph](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Passage](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Sewing](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.


* [Forest §§1–2](overlap_division_forest_dec25.md)
  **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**.
* [Angles §§2–3](overlap_spectrum_angles_dec25.md)
  **adbbd09d7f19999bfd1356b3c84a31726c380523**.

## 1. The comparison and its order of use

Fix the period $d$, output level $t$ and row
$U$ of Release, including the cubic case.
Use the original $A$ and $W$ of that estimate,
with $h$ the first ternary width in fine units
having $ah\ge y^{-3}$. Recall $a=a_N$,
$m_s=a_0/a_s$, $M=m_N$, $H_s=M/m_s$,
$y=x_N=x+(11/(3\pi^2))\log M$. Let $\nu(U)$
be the normalized coefficient measure on $A$
with every output slot at $t$ retained.

Take a fixed product of gauge averages of
Widths (1), at arbitrary allowed widths in
fine units. For each term select a fixed
integer $B\ge 8$ so that every width is
either at most $y^B$ or at least $y^{B+8}$.
For $b$ labels one of $8,16,\ldots,8(b+1)$
works by disjointness of the intervening
open intervals. The choice can vary with
$N$. Write $E_<$ for the product on the
smaller widths and $\bar E_<$ for the
product of their **individual unmarked
vacuum means**. Keep the other product
$E_\ge$ as a function of the actual links.
Each factor may also be a bounded Borel
stencil average as in Gauge §1 with the
same weights. The notation for products
also applies to each fixed coefficient of
the corresponding exponential.

Let $P$ be any fixed coefficient of the
comparison exponential $\widehat Z$ of
Table (3). This includes the mixed
nested contacts with arbitrary allowed
tree budgets, the two straight connectors,
the identity ray entries, the bounded
numerical local entries and the actual
birth pairs. One can use finite products
of entries or $P=1$. At this stage these
are **multipliers**. We have not replaced
a measured fermion coefficient by these
entries. For fixed local factors we can also
use their own unmarked means at finite cutoff.
Use the original source signs throughout.

Denote the coefficient on $(W,A)$ with the
indicated multipliers by $\nu_W(U;P E_<E_\ge)$,
and product probability Haar on the microscopic
links by $H$. We prove
$$
 \boxed{\displaystyle
  \|\nu_W(U;P E_<E_\ge)
       -\bar E_< W_*(P E_\ge\,dH)\otimes\nu(U)\|_{\rm TV}
                        \le C_{t,d} e^{-c y^{1/40}} .}              \tag{1}
$$
The bound is uniform with the fixed data
and budgets of Schedule and includes the
empty product. In particular it applies
before testing by a bounded joint function
of the measured graph and the output
history. The measured factor on the right
has uniformly bounded variation. On
projection to the fixed graph $W_0$ it has
the selected limit of Schedule §3 for this
list of averages and contacts, using the
regularity and limit choices there. This
last assertion concerns the measured factor
alone. We use its boundedness before taking
any limit of the microscopic Ward row.
The distinction matters for unbounded
normalizations of individual mixings.

## 2. Products on polynomially many fine spacings

We first prove
$$
  \|\nu(U;E_<)-\bar E_<\,\nu(U)\|_{\rm TV}
                            \le C_{t,d} e^{-c y^{1/40}}             \tag{2}
$$
on $A$ alone. Extra factors in the product
here may include averages of fixed microscopic
singlets of polynomial envelope by scaling.
Telescope one label $Y$ at a time and use its
site differences $Y_v-\mathbb E_0Y_v$ before
summing the positions $v$. Keep the other
averages expanded by their original positions.
All absolute weight sums are bounded. Any
constant factors already replaced are harmless.

Use the grouping of Release §§3–4 with
$$
  T=\exp(y^{1/40}),\qquad
  r_0=\min\{r:m_r\ge T\}.
$$
For the **distance** test only replace $T$
by $D=\lceil y^{K+2}\rceil$, with $K$ as
in Release §3 for this finite list. The
proof of separation there is unchanged.
Indeed its two errors before undoing radii
use $e^{-cD/b_N}$ and $e^{-c y^K/b_s}$,
still sufficient. Here $b_s=\lceil(\log
x_s)^2\rceil$. Use the estimate (2) of
Release with exponent loss $1/100$.
All inspections have $x_s\ge c y^{1/40}$
and the stronger version of Release (7)
with $\exp(-S_l^{3/2})$ in place of
$\exp(-2 S_l^{3/2})$ holds as well.

For the sites first eligible **after**
$r_0$ and the never eligible leaves, keep
all numerical positions fixed in estimating.
There are at most $C(1+D)^4 L_r^4$ first
sites on any such level $r$, where
$L_r=m_r/m_{r-1}$, and at most $C(1+D)^4$
never eligible leaves. The total parity of
the gauge windows is zero. Thus Release
(6)–(7) bounds their contribution after
the descendant sum and the bounded weight
sums by
$$
          C y^C e^{C y^{1/100}} T^{-9/10}
                              \le C e^{-c y^{1/40}} .                \tag{3}
$$
The errors at all levels still cost
$C e^{-c y^2}$. This includes the raw
endpoint on which all preceding tests
failed. Only at $r_0$ itself do we have
the larger count $C T^4 L_{r_0}^4$.

Fix one site at $r_0$ and sum only the
locations making it eligible. With the
other positions fixed, this restriction
multiplies the weights of $Y$ by a
deterministic indicator on $v$. Keep it
in those weights, on the term and on its
own site mean. For a descendant at $s$
the product of the earlier failures and
the last clean test in Release (5)
is now independent of $v$. The regular
action of Release §3 after replacement
also has coefficients independent of $v$.
We may therefore **sum this average**
before estimating the action. On the
resulting original histories the bounded
multipliers of the other positions can
be dropped in the absolute integral.

For $H_s<M^{1/2}$ the power
$m_s^{-9/10}\le M^{-9/20}$ in Release
(6) suffices even with the larger initial
count, by (7) there. This also handles the
failed term at $N$. Otherwise use the
following two bounds. Let $\mathcal S$ be
the sum of $S_l^{3/2}$ over the preceding
failed levels, $r_0\le l<s$. On a formal
monomial of $k$ slots and cover $n$ of the
regular action the estimate by Mixed (2)
is
$$
     C y^C e^{C_0 n} h_s^k 2^{-k}
                   e^{-2\mathcal S} m_s^{-7/5}.                    \tag{4}
$$
Here $h_s$ is the slot weight, distinct
from the measured side $h$. We used only
boundedness of the restricted average.
Every $k$ is odd. For $k>y^{1/20}$ keep
the extra $2^{-k}$. For $k\le y^{1/20}$
expand the projected operators at $s$
as in Block §3. Use Gauge (2) on each list
of ordered centered letters and adjoints,
dropping the entire inspection multiplier.
The coefficient dependence of the projections
is bounded by the numerical row sums of
Block, uniform on the histories. Their
pre-ratio constants, including the fixed
spin choices, cost at most a fixed power
of $y$ per slot by Step. This gives the
second bound
$$
          C\exp\{C(1+k)\log y-c y^{1/5}\log y\}.
$$
Taking its geometric mean with (4) and
absorbing the logarithmic loss gives
$$
     C e^{-c' y^{1/5}\log y} e^{C_0 n} h_s^k
                          e^{-\mathcal S} m_s^{-7/10}.              \tag{5}
$$
In particular no estimate conditional on
the absence of flags was needed.

Apply the singleton cost Release (2)
with the cover reserve in (4)–(5).
The resulting powers of $m_s$ are
$-9/10$ and $-1/5$ at high and low degrees
respectively. The factor $e^{-\mathcal S}$
already pays all descendant counts. Even
after the initial count the cost of these
successes is bounded by
$$
 C y^C e^{C y^{1/100}+4 y^{1/40}}
             \left(2^{-y^{1/20}}+e^{-c' y^{1/5}\log y}\right).
$$
This and (3) give (2) by telescoping.
In particular the second use of the moment
estimate was made on a linear action on
the full original ket. A bound for the
normalized gauge measure with no exterior
insertions would not suffice.


## 3. Sparse straight runs on a finer grid

We give the needed extension of Graph §3. Let
$h'$ be ternary with $y^{B+8}\le h'\le h$.
In addition to $W$ allow a polynomial in $y$
number of prescribed straight runs on the
width-$h'$ grid, with endpoints at its vertices.
One can also keep the descents from width-$h'$
corners to the fixed rounded polygon vertices.
Call this enlarged set of products $D'$.
In this paragraph a polynomial count has a
fixed bound $C(1+y)^C$. There is **no** such
bound on the number of fine bonds in a run.
Take as the coefficient on the original histories
the row $U$ with a fixed number of additional
singlet windows as in Release §1, of radii
$\le C y^B$ including all positions used by
the arguments. Denote the original marginal
on $A$ by $\nu_A$. Then for every $p>0$
$$
        \|\nu_{D',A}-D'_*H\otimes\nu_A\|_{\rm TV}
                                                   \le C_p a^p .    \tag{6}
$$
Here the positions may be chosen separately
for each summand, and the additional coefficients
may have fixed polynomial cost in $M$. The
same result holds for the unmarked coefficient
in place of $U$.

First truncate and expand just for Passage as
in the last paragraph of Release §4. On any
single-use straight stretch of length at least
$D_0'=\lceil y^{B+6}\rceil$ use Source §2.
Indeed a bounded number of windows and the
assigned coordinates occupy at most $C y^B$
bonds on a straight half circuit, even with
the necessary $100\lceil y^4\rceil$ exclusions.
There remains a free interval of length
$\lceil y^6\rceil$ after separating from those
windows. A longer circuit can be cut at a seam
with the same conclusion on a half interval.
On this free stretch all measured factors
using the selected product do so through
its **one** value. After applying the common
composition map the replacement costs at most
$C_{p'} a^{p'}$ for any prescribed $p'$, with
the microscopic absolute expansion costs included.
Thereafter use the original marginal on the
remaining arguments as in Graph. In particular
a site rotation is performed on the full
covariant coefficient.

For a nonaxial polygon representative the
interior of Graph §3 gives at least
$c\lceil a^{-1/4}\rceil$ candidate runs of
length at least $c a^{-3/4}$ with distinct
rounded values of one transverse coordinate.
Exclude the lines of the full width-$h$
grid. This costs at most $C(1+y^3)$ of the
candidates. Each additional parallel run
excludes at most one further value on the
chosen lift, up to bounded period copies.
The descents to fixed endpoints remain
inside the endpoint neighborhoods, and have
only $C(1+y)$ runs in any case. Thus a
candidate remains, and the representative
is replaced as in Graph. In particular
one does not discard all the lines of a
**full** $h'$ grid, which could remove
all the candidates in this argument.

The remaining fixed axial representatives
off the width-$h'$ grid lines have an
unused straight interior by the same
separation from other representatives
and endpoints. On a grid line a descent
to a vertex inside an edge of that grid
lies on the line. Off the lines the
endpoint occurs only at the end of its
own remaining descent and a rotation
there makes that descent independent
Haar. The full output and $A$ are fixed,
since $h'\mid h\mid H_t$ by Sewing (1)
and the site lies off the $h'$ vertices.
A site used internally by a different
path contributes no net rotation.

On each remaining grid line split the
union of the straight products at their
ends, at all intervening $h'$ vertices
and at all fixed polygon endpoints on
the line. This gives at most $C M^C$
intervals, even counting the full
fine grid. Transverse crossings share
no bond. A width-$h'$ edge contains
at most one extra fixed vertex eventually,
since $ah'\le ah\to0$. Apply the long
replacement to all intervals of length
at least $D_0'$, using an exponent above
$p$ plus all counting losses. The remaining
nonempty short intervals have a free end
off the $h'$ vertices on just one such
interval. Indeed $h'>2D_0'$ and two
distinct grid lines can meet only at a
vertex. Rotation at that end removes each
short product exactly. Subdivision,
reversal and the same-value rule are
identical under fine Haar, where all the
replacements are exact. This proves (6)
after the common composition and restoration
of the tails. All estimates are on the
actual arguments, with no assertion of
convergence of a changing Borel test.

## 4. The tree factors and the comparison

Take $h'$ equal to the minimum of $h$ and
the widths in $E_\ge$. At fixed sites of
the latter product its additional reads
are a fixed number of straight runs on
the $h'$ grid. The smaller averages, at
specified sites, are invariant windows
of the size in §3. Any constant stencil
multipliers of their radii are harmless
in (6).

Expand the entries of $P$ at their actual
widths and positions. The sum of absolute
numerical weights with the transports
bounded in operator norm is polynomial in
$y$. For example the scalar site envelopes
of two nested rows give at each width pair
at most the product of the two counting
norms by Cauchy–Schwarz. Sum in the widths
by their square budgets and the bound
$1+\log(d/a)/\log3$ on the number of widths.
The birth adds a factor at most $d/2$
by the formula of Schedule §3. The other
entries have bounded costs by the fixed
profiles and the table. Each term thus
uses a bounded number of nested connections
in the forest and fixed straight connectors.
One need not expand a long transport into
a product with an absolute sum over all
its internal colors.

Use the rotations of Forest (1) and
Angles §2 off the width-$h'$ vertices
and the fixed polygon endpoints. They fix
the small gauge singlets and $U$, and
act trivially on $W$, the straight reads
of $E_\ge$, the fixed straight connectors
and $A$. The rotation of the lower tree
edges is therefore exact. In each cell
there is at most one additional fixed
polygon vertex. All lower forest variables
on branches off its chain become independent
Haar by leaf removal. On the chain their
product is held equal to the descent
in §3. The other edges there can be
integrated independently with the last
one determined by this product. This rule
applies to the whole term with its repetitions.
The resulting multiplier is bounded by
the original numerical envelope and depends
only on the retained descents and the upper
transports. An upper connection uses at
most $C(1+y)$ straight runs with endpoints
on the $h'$ grid, by the digit count of
Table §2. The same rotations under fine
Haar yield the identical function. If
width-$h$ descents are requested in $W$,
their part down to the $h'$ corners uses
just such upper runs.

Apply (6) to each term with these additional
arguments. Restore the multipliers and
undo the averaging under Haar. Since the
resulting product measure has the same
marginal on $A$ for every upper term and
site of $E_\ge$, summing gives
$$
            W_*(P E_\ge\,dH)\otimes\nu(U;E_<)
$$
up to $C_p a^p$ for any fixed $p$. The
lower average positions have been summed
in that marginal, with all coincidences
kept. The numerical envelopes would suffice
to multiply (2). In fact the variation
of $W_*(P E_\ge\,dH)$ is uniformly bounded
by Forest (2) and the Haar moment estimate
of Sewing §4 on the entire contact product,
since the additional gauge factors are
bounded. This proves (1).

For the fixed graph projection compare the
widths in $E_\ge$ below $h$ with their
own means on the Haar side. Their Haar
variance is at most $C_d(au)^4$ at side
$u$ in fine units by the overlap count
of Sewing §2. Their Haar means differ
from the original unmarked means by
$C_p a^p$ by Source §2 on the fixed
number of distinct edges per stencil.
The resulting error is at most
$C_d(y^{-6}+a^p)$ on the measured
factor by Cauchy–Schwarz and Sewing §4.
Schedule §3 now gives its stated selected
limit for the entire measured list in
§1. For the use of (1) on a linear
combination of rows it suffices to have
a bounded **combined** marginal before
making this last comparison. In particular
there is no use of a power of $1/y$ to
compensate an unrestricted exponential
loss in a singleton norm.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
