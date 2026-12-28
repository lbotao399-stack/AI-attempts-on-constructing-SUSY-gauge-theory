# Resolving all contact coefficients in a measured basis through weight four

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **8c2a75a0e9fd5cf198b1e987f301b02ce37bf79d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Odd rank (1)–(10), especially §§4–5](overlap_odd_rank_dec27.md)
  **620dbe6840ddebf8b67a0ca25da347f0d9d497de**.
* [Spin rank (1)–(8)](overlap_spin_rank_dec27.md)
  **8a3db1e2973ee21afa068252b6079a4616edc9dc**.
* [Equations (1)–(5), (12)–(17)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Null (5)–(6), (13)–(22)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Products (2)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Incidence (1)–(6)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Calibration (1)–(7)](overlap_variation_calibration_dec27.md)
  **360329061f0690f8a7c174d59eeab8ac0d6a1a01**.
* [Deletion (1)–(2)](overlap_variation_deletion_dec27.md)
  **9d55ce21d0122ce06d91e4024b8cc3c24b1a2f38**.
* [Spin (1)–(9)](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Period (1)](overlap_variation_spin_volume_dec27.md)
  **d74a183219329118aa63866e0ec8a220aae32de9**.
* [Hits (1)–(8)](overlap_marginal_hits_dec27.md)
  **040b0ea1ceb9c61557941c00b36f3505e49a0d6d**.
* [Current (1)–(5)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Projection (1)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Full rows (1)–(4)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Supercurrent (9), (9a)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Opposite (3)–(5)](overlap_opposite_calibration_dec27.md)
  **d7003188eb3d09a7a48ea8044471a571736f8497**.
* [Symmetry, Proposition 1](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Limits (1), (8), §4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.

Use the zero vacuum energy choice of Symmetry. Fix the
reference levels, equation stencils, complements and full
product prescription as in the two rank arguments. All
estimates below concern centered auxiliary measurements,
with the common history and stabilized graph of Incidence.
At fixed selected period $d$ and fixed output level $s$ the
norm is total variation of coefficient measures with the
exterior norm of Limits. The second limit concerns the
local tests there. We suppress $d$ and use $N$ for the
cutoff. A convergent numerical map will mean a map with
both successive limits in operator norm, with no additional
choice of subsequence.

## 1. The division statement

Consider an ordered list $I$ of physical fields of dimensions
$3,7/2,4$. Keep arbitrary coincidences, including that of
the equation at $x_0$ with both fields and measurement.
Treat derivatives on the profile of a lower field as part
of its test. A derivative in a field coordinate stays in
that coordinate. The list is fixed in each assertion.

The difficulty is that the primary row of an equation
can mix with new rows of **the same weight** on every
nonempty subset of the weight-four labels. Their coefficients
before completing the products can grow with the cutoff.
Detecting the rank of the singleton does not bound these
coefficients.

We use two spaces of raw rows, denoted by $E_0,E_1$.
The suffix $p=0,1$ specifies total weight $4+p/2$ and parity.
All rows act by the output contact of Incidence (1).
Write $\mathcal R_{p,N}(v;I)(h)$ for this action of a
column $v\in E_p$, with the **unchanged** completed product
of $I$, on a smooth joint profile $h$.

* $E_0=M_4(\mathbb C)$. The row with column $g$ is the
  replacement $B_s(1-D)g_N$ of Deletion. Thus for actual
  equation coefficients $\alpha$ with the reference factor
  outside, its argument is
  $g=2a_r^4h_N^{-2}\mathsf C^{-1}\alpha$.
  Here $\mathsf C$ is the skew spin pairing, $D$ the
  microscopic half-overlap, and $B_s$ the measured column
  with the common draws. Deletion (2) is an exact identity
  before taking any limit.
* $E_1=\mathbb C^{16}\oplus\mathbb C^{24}$. Use the rows
  of Odd rank §1, with their full operators of Equations
  (2), (4). The first block multiplies the gauge equation
  by a gluino and the second the gluino equation by a
  clover. Include $a_r^4$ in a coefficient if it occurs.
  Thus the order of the blocks is $(b_N,a_N)$ of Odd
  rank §4. In particular these rows act on the conditional
  law and on the exterior slots with both terms in
  Incidence (2).

For a subset $J$ let $h_J$ be the restriction $x_i=x_0$
for $i\in J$, and put
$$
       p(J)=p-2\sum_{i\in J}(4-\Delta_i),\qquad
       \mathcal J_p(I)=\{J\subseteq I:p(J)\ge0\}.                 \tag{1}
$$
For $p=0$ only sets of dimension-four labels qualify.
For $p=1$ one may additionally consume one $7/2$ label.
In either case include the empty set. These are precisely
the sets on which Incidence permits a row, and only the
zeroth relative jet occurs. Indeed the total weight
available is $4+p(J)/2$ before taking that jet. There are
no equations below four. At the two weights all other
basis vectors of the null space are summations by parts
with identically zero operation, by Equations (5) and
the counts in Calibration §1 and Odd rank §1.

Take any numerical columns $c_N[J]\in E_{p(J)}$ depending
only on the indicated labels, multilinearly in those fields.
They can also be linear maps on a fixed finite space of
inputs. They must be common to the measurements, profiles
and complementary lists, including the list $J$ by itself.
Consider the family
$$
       F_{p,N}(I)(h)=
          \sum_{J\in\mathcal J_p(I)}\!\pm
             \mathcal R_{p(J),N}(c_N[J];I\setminus J)(h_J).       \tag{2}
$$
Take this simultaneously on all sublists. Results also
hold if a remainder tending to zero on each such list
in the indicated cutoff norm is added to (2), with exact
finite identities then applying to its displayed part.

**Theorem 1.** There are fixed families of $16$ even and
$40$ odd completed operations $\mathcal B_{p,N}$ defined
in §2. Each converges on all lists in the two stated senses.
For every (2) there are unique coefficient columns $d_N[J]$
in the corresponding spaces, beyond successive regulator
thresholds, such that
$$
 \boxed{\displaystyle
      F_{p,N}(I)(h)=
        \sum_{J\in\mathcal J_p(I)}\!\pm
           \mathcal B_{p(J),N}(d_N[J];I\setminus J)(h_J).}        \tag{3}
$$
This holds at finite cutoff in the raw row expansion.
A fixed finite system of local measurements on the sublists
also determines all the columns. The following conditions
are equivalent.

1. The values of (2) on that system have the two limits.
2. All $d_N[J]$ converge.
3. On **every** sublist the actions converge in variation
   at each fixed $s,d$ in the stated range, followed by
   convergence on the local reads.

Only the first limit is needed for the corresponding
fixed-period equivalence at sufficiently large $d$. At fixed
basis the limiting action on all sublists uniquely determines
the limiting coefficients. In particular each summand of (3) has a limit
when the whole family passes the tests. The ordinary
spin action can be used in place of the completed even
operations as specified in §4.

### Signs and restrictions

Keep the signed arguments of Incidence, so a coefficient
on a sublist first uses the designated labels immediately
following the root in their inherited order. Inserting
this coefficient in a larger word moves these labels to
the front with their ordered source signs. The sign of
a row in the sublist formula itself is included in its
column. This convention applies to (2) and (3) together.

For $K\subseteq J\in\mathcal J_p(I)$,
first consuming $K$ and then $J\setminus K$ uses
$(h_K)_{J\setminus K}=h_J$. The product of external
signs equals the sign for $J$ followed by the internal
permutation of $K$ to the front of $J$. The last
permutation has positive sign because $J$ has at most
one odd label. To check the external signs, each odd
label outside $J$ preceding its odd label contributes
one interchange, made at exactly one of the two stages.
The rule also follows by taking the coefficient of the
even source exponential before moving the tagged labels
back. Thus the following numerical recursions use ordinary
sums over subsets. No factorial enters, even when two
physical coordinates agree. The coincident profile has
the product spin transition, exactly that of the new root
of parity $p(J)$.

## 2. A choice of convergent operations

Write $\mathcal D_N(V;I)$ for the completed sum of
Incidence (3) in the prescription above, linear in a
physical null vector $V$. Use a common Taylor order
large enough for the finitely many lists in a calculation.
Increasing it does not add a row in the range (1). The
coefficient on each sublist comes from Null (19)–(20)
on that sublist alone. Thus $\mathcal D_N$ has form
(2), with the same row data at all output levels.
Both limit assertions follow from Incidence.

Use the $16$ physical vectors $W_*$ of Spin rank §4
as columns. Fix matrix units in $E_0$ and put
$$
     \mathcal B_{0,N}=\mathcal D_N(W_*)G_N(W_*)^{-1}.               \tag{4}
$$
By Spin rank (8) and Calibration (1) this inverse exists
and converges. The raw primary of (4) has matrix $1$ on
$E_0$. The basis identification here uses the physical
matrix with $h_N^{-2}$ included.

For the odd rows fix the physical lists $W,U$ of Odd
rank §4. For $W$ the $16$ columns came from Maxwell
equations, and for $U$ the $24$ came from Dirac equations.
Use
$$
 \begin{aligned}
 \mathcal B_{1,N}
    &=\big(\mathcal D_N(W),\
             \mathcal D_N(U)-\mathcal D_N(W)\lambda_N(U)\big),\\
 A_{1,N}&=
     \begin{pmatrix}
       b_N(W)&0\\
       a_N(W)&a_N(U)-a_N(W)\lambda_N(U)
     \end{pmatrix},
 \qquad A_{0,N}=1 .                                                \tag{5}
 \end{aligned}
$$
The matrices $A_{p,N}$ are the raw primary coefficients.
Both diagonal blocks in $A_{1,N}$ are invertible beyond
the successive thresholds by Odd rank (7)–(10).
The subtraction uses the **finite** matrix
$\lambda_N(U)=b_N(W)^{-1}b_N(U)$ on the entire completed
action. The gauge component of the second primary vanishes
exactly. All the actions in (4)–(5) converge by the
convergence of their numerical multipliers. No separate
convergence of $A_{1,N}$ is used.

## 3. Exact division and detection

Denote by $A_{p,N}[J]$ the raw coefficient of (4) or
(5) on $J$, a map from $E_p$ to $E_{p(J)}$. In particular
$A_{p,N}[\varnothing]=A_{p,N}$. Expand the right hand
side of (3) using (2) on the complementary lists.
By the sign and profile calculation in §1 the coefficient
of the raw action with consumed set $J$ is
$$
      \sum_{K\subseteq J} A_{p(K),N}[J\setminus K]\,d_N[K] .
$$
Set this equal to $c_N[J]$. The recursion in increasing
cardinality is
$$
 d_N[J]= A_{p(J),N}^{-1}
     \left(c_N[J]-
        \sum_{K\subsetneq J}
          A_{p(K),N}[J\setminus K]\,d_N[K]\right).                \tag{6}
$$
Every proper subset in this sum is admissible and the
second operation has enough remaining weight. This proves
the finite identity and its uniqueness in coefficients.
It also proves that the solution only needs the labels
of $J$. Applying (6) a priori to growing coefficients
does not give the required uniform bounds.

For the estimates, choose the following two systems once.

* For the even action use the $36$ tests of Spin rank
  (1)–(3), at one sufficiently large fixed level index $q$.
  On the empty physical list their limiting matrix on
  (4) is $g\mapsto D_q n(g)$. Here $D_q$ is nonsingular
  and $n$ is injective by Calibration (3). Fix $16$
  independent rows.
* For the odd action use the $40$ tests of Odd rank §3
  at its fixed index. The limiting matrix on (5) is
  invertible. Indeed on the full list $(W,U)$ it is
  invertible by Odd rank §4 and the right multiplication
  in (5) is block triangular with diagonal $1$.

These are empty-list tests. Both near and far labels in
each test are **auxiliary measurements**. Any limiting
constants used to center them can be fixed in advance,
or implemented by the corresponding linear combination
of the finite raw tests. Fixing the window indices fixes
the physical sizes, profiles, masks and observation levels.
Let $T_{p,N}$ be the matrices on the empty-list actions
of (4), (5). The matrices and their inverses converge
in the two limits. For the inverses this follows by first
choosing $d$ large enough that the cutoff limits are in
a small invertible neighborhood of the final matrices.
Then choose $N$ sufficiently large depending on $d$.

For each admissible $J$ take the list consisting **just**
of $J$, and the tests for $p(J)$. Extend each root
profile $f$ of this test to a joint profile
$$
                 h(x_0,x_J)=f(x_0)\prod_{i\in J}\phi_i(x_i)
                                                                    \tag{7}
$$
with $\phi_i=1$ on a neighborhood of the support of $f$
in the same local chart, using smooth compact extensions.
For odd labels choose the lifted trivializations there
and extend by the required spin signs. In particular if
$p=1$ and $p(J)=0$, the original root and the unique odd
field have paired antiperiodic signs, so $h_J=f$ is
periodic. The test remains local after extension. All the
root profiles are supported in fixed cells strictly inside
the period for large $d$.

Let $y_N[J]$ be the column of these readings of the left
side of (3). Let $T_N[J,K]$ be the corresponding matrix
of the $K$ term on the right, with its sign, complementary
fields, and restricted test from (7). Each such matrix
converges by §2. Importantly,
$T_N[J,J]=T_{p(J),N}$. Consequently
$$
      d_N[J]=T_{p(J),N}^{-1}
           \left(y_N[J]-\sum_{K\subsetneq J}
                    T_N[J,K]d_N[K]\right).                       \tag{8}
$$
Apply (8) starting with the empty list. The first condition
of Theorem 1 implies the second in both limits. Use a
fixed basis in every physical coordinate space and each
space of inputs. The number of sublists and entries is
finite, proving norm convergence of the multilinear
maps. The second condition implies the third directly
by (3). The third implies the first since all selected
tests are among the allowed ones. This proves Theorem 1.
The same triangular argument with the limiting matrices
shows that the limiting coefficients are unique even if
one uses another system of successful detectors in (8).

For a quantitative version, the joint matrix with blocks
$T_N[J,K]$ below the diagonal, $T_{p(J),N}$ on it and
zeros elsewhere tends to an invertible matrix. For a fixed
list there is therefore a constant $C_I$ with
$$
   \max_J\|d_N[J]\|\le C_I\max_J\|y_N[J]\|
                                                                    \tag{9}
$$
beyond the successive thresholds. Perturbing the test
values by $o(1)$ gives the same limiting coefficients.
The proof never estimates the inverse of a matrix of
**bare** gauge responses by itself.

## 4. Ordinary spin actions on arbitrary coinciding lists

Write $\mathcal S_N(g;I)$ for the spin action of Spin
(1) at $t=N$, with the unmodified measured column
$B_s g_N$. Its entire response, including all further
hits, converges by Spin (2)–(3), (9) and Period (1).
The sum of positive excesses in Spin (2) is zero.
For (4) define the numerical maps
$$
       H_N[J]=\sum_{K\subseteq J}m_{d,N}(J\setminus K)
                                        \,A_{0,N}[K],             \tag{10}
$$
where $J$ consists of dimension-four labels and the maps
$m_{d,N}$ have the signs of Hits (8). In particular
$H_N[\varnothing]=m_{d,N}(\varnothing)\to1$.

**Theorem 2.** All $H_N[J]$ converge, and for
$g\in E_0$ one has
$$
 \begin{aligned}
   \mathcal B_{0,N}(g;I)(h)&=
      \sum_{J\subseteq I_4}
       \mathcal S_N(H_N[J]g;I\setminus J)(h_J)+E_N,\\
   \|E_N\|_{\rm TV}&\le C_{\epsilon,s,d,I,h}
               M_{0,N}^{-1/3+\epsilon}\|g\|\qquad(\epsilon>0),
                                                               \tag{11}
 \end{aligned}
$$
where $I_4$ is the set of dimension-four labels and
$M_{0,N}=a_0/a_N$. All profile losses here and below
use finite smooth norms for a fixed list.

Indeed the exact even coefficients $A_{0,N}[K]$ cost
at most $C_{\epsilon,d,I}M_{0,N}^\epsilon$ for every
positive $\epsilon$. For the empty list this is immediate.
For each other $K$ use Null (15), (21) at weight four,
including the boundedness of the complementary field
coordinates, the conversion in Calibration (1) and the
bounded inverse in (4). The factor $h_N^{-2}$ is kept
in the matrix, as in Opposite (3). Apply Hits (1) to
the raw terms with those coefficients. There are no
odd permutations among consumed labels. A raw action
at $K$ and a hit on $J\setminus K$ gives the term of
(10) with precisely the argument $h_J$. This proves (11)
before any convergence of (10) has been shown.

Now repeat (8) with the even tests, using
$\mathcal S_N$ in place of the completed basis on the
right. Its singleton matrix has the same invertible limit.
In fact (11) on the empty list gives this by
$H_N[\varnothing]\to1$ and convergence of the spin
action. The left side of (11) converges. Each test of
the error vanishes first at fixed $d$, taking for example
$\epsilon=1/12$. Thus (8) on the finitely many sublists
gives both limits of (10), again in operator norm. This
proves Theorem 2.

More generally for a convergent (2) of even type the
effective spin coefficient on $J$ is
$$
  \sum_{K\subseteq J} H_N[J\setminus K]d_N[K]
     =\sum_{K\subseteq J}m_{d,N}(J\setminus K)c_N[K].              \tag{12}
$$
The equality follows by expanding (10) and (6) and
grouping chains of nested sets. Both limits now follow
for this actual sum. Every spin response in (11)–(12)
uses the full completed complementary product. A further
positive hit already counted in that product is never
inserted again.

For odd type retain the $\mathcal B_{1,N}$ terms of
(3) with $J\subseteq I_4$. For each $J$ with $p(J)=0$
replace the even basis by (11). The resulting coefficient
of the ordinary spin action on the remaining list is
$$
         \sum_{\substack{K\subseteq J\\p(K)=0}}
                 H_N[J\setminus K]\,d_N[K].                       \tag{13}
$$
There is one common external sign for $J$. Equation (13)
converges on every such set, with the error order of (11)
at fixed $s,d$. This produces a convergent description by
forty completed odd equations and ordinary spin actions.


## 5. What is separated

**Physical null vectors.** Theorem 1 applies to
$\mathcal D_N(V)$ itself at both weights, by Incidence.
For even $V$, $d_N[\varnothing]=G_N(V)$.
For odd $V$, $d_N[\varnothing]=(\lambda_N(V),\mu_N(V))$,
as is seen by multiplying (5) by this column and using
Odd rank (8)–(10). In particular on a vector in the
limiting measurement kernel the empty-set coefficient
vanishes in the limit on **all** lists. All that remains
is a sum on nonempty incident diagonals. This conclusion
uses convergence of the normalized completed operations
beside the other labels.

**Current.** Apply the same division to Current (2),
Projection (2) with its completion, and the completed
difference giving Projection (6). These cases use full
rows. In detail, at weight $9/2$ the $F_\pi$ and
$X_i$ multipliers in Equations (2), (4) have neither
differences nor multiplicity of color contractions.
Contracting the first set with $\gamma(F)$ gives
the first full row of Supercurrent (9) with both charges
restored. Contracting the second set with $\gamma_\nu$
gives its full second row, including the trace and
$-(\mathcal X_\nu^aD)X$ in (9a). The term with three
letters reverses sign on conversion from operator to
field order by Equations §2. The common factors are
$2/(h_Nt_N)$ in the first row and $1/(h_Nt_N)$ in
the second. This identifies the raw spaces at the
microscopic level. Choosing a charge projection on a
single term inside a contact would invalidate this use
of the rows. The sublists use the fixed bases of Null
and Incidence as in Current §3. At the two weights we
use those of §1 throughout, expanding any fixed linear
combinations back into those actual stencils.

The convergence hypothesis is Current (2), Projection
§2 or Projection (4), (6)–(7), respectively. On the
completed difference the first block of
$d_N[\varnothing]$ vanishes exactly. Thus the pure
gluino primary there has convergent coordinates on the
$24$ pure primary columns of (5), with converging further
contact coefficients for **every** dimension-four
subset and every subset with one $7/2$ entry.
Reflected outputs use the corresponding coefficients in
their own channels.

**One $7/2$ contact.** If no dimension-four label occurs,
then for an odd family the entire calculation reduces to
$$
 \begin{aligned}
     v_N&=A_{1,N}^{-1}c_N[\varnothing],\\
     G_N^{\rm rel}(i)&=c_N[\{i\}]-A_{1,N}[\{i\}]v_N
                      \qquad(\Delta_i=7/2).                       \tag{14}
 \end{aligned}
$$
Every one of the sixteen entries of each difference
has both limits. For example use the completed
difference in Opposite §3. Its first term on the second
line is exactly the physical $g_N(V;O_i)$ of Opposite
(3). The coefficient subtracted in (14) is on the
**same** spin scale. With the prescribed ordering it
is the sum of the matrices of the $24$ basis columns
multiplied by the second block of $v_N$. Both
$G_N^{\rm rel}$ and the corresponding ordinary spin
coefficients have the same limits by (13). This
separates all spin directions **relative to the
completed basis**. Opposite (4) has different content,
giving the absolute opposite rows without this subtraction.

**Boundary.** The elementary substitutions from the
bare gauge or Dirac rows to (5) need not have convergent
inverse coefficients without the accompanying readings.
Neither (10) nor (12) bounds a single growing raw summand
by itself. In particular the division leaves open the
pure gluino normalization relative to the current, the
absolute weak gauge derivative on arbitrary fermionic
measurements, and the separate raw contact limits at
dimension four. Higher physical weights can increase the
available jet order and introduce new row spaces. No
grade change is asserted.

## 6. Algebra check

With Python 3, the command
~~~sh
python3 -I -B -W error check_overlap_measured_division_dec27.py
~~~
gave
~~~text
Nested sign checks and negative cases 64452 13242
Recovered columns and spin checks 200 160
~~~
The first test uses all words of lengths one through
six on the three doubled weights and moves the selected
odd symbols by adjacent interchanges. The second uses
ten integer systems with noncommuting blocks of the
stated sizes. It compares (6) with the sublist
measurements of (8), then both signed expansions on a
seven-label word with three odd entries. The last test
regroups the two orders of incidence and spin replacement
in (12)–(13). These finite checks exercise the algebra.
They give no bound on the physical response matrices.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
