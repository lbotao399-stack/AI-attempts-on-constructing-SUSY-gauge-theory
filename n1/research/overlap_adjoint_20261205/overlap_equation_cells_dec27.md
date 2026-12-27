# The microscopic force with measured equations and ordinary gluinos

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Force (1)–(3)](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Suffix (1)–(2)](overlap_equation_suffix_dec27.md)
  **5fa8743df1527e46395b40f01ea808a230f12692**.
* [Block (2)–(3)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Contacts (1), §3](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Joint §§2–5](overlap_coincident_marks_joint_dec26.md)
  **a3348140cdf037f67baf19cd973978ded77665be**.
* [Retained (1), (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Saturation §1](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Paths §§1–2](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Source (3)–(6)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Graph §§1–3](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Passage (1)–(7)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Schedule §1](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Family (1)](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.


## 1. The measured coefficient

Fix the selected physical period $d$ and output level
$t$ in Force. At spacing $a=a_N$ write $M=a_0/a$
and $y=x_N=x+(11/(3\pi^2))\log M$. Denote by $A$
the history from $t$ down to zero including the
gauge field at $t$. Retain the whole exterior output
there. Use one of the single linear insertions $U$
of Force §1 on the original lattice. The gauge
coefficient of its centered letter may include the
forces, failed masks and displaced overlap kernels
specified there. No regularity of a test on the
measured links will be required.

Keep any fixed list of positive physical widths
$u=3^j/32\le d/32$ in Schedule §1, all their
ordinary rows with or without the shared noise,
and the equation rows with their combined equation
subtraction. Keep the measured graph $W$ of Sewing
with the grid of side $h$ in bonds,
$y^{-3}\le ah<3y^{-3}$, the prescribed polygons
and fixed grids composed from it, with reversals,
repetitions and subdivisions as in Graph. We
may include its descents to the fixed endpoints.
Use the original draws throughout.

For clarity take source order. Use $\theta$ for the
column of the microscopic insertion with its **one**
odd mark, $\xi,\eta,\zeta$ for the equation, ordinary
and output sources. In the notation of Contacts,
$F$ is the equation row matrix before $D$, $V$ the
ordinary row matrix before $\sqrt a$, $B_t$ the
actual output column map and $C$ the charge matrix.
Write $r=\sqrt a\,V^T\eta$, $z=B_t^T\zeta$ and
use $N$ within (1) for the common birth matrix.
The occupied state $\Psi$ has centered coefficient
map $\Phi$ of Words. With the output centered
relative to itself and to $U$, the integrand is
$$
 \begin{aligned}
 \widehat Z&=\exp(\xi^T F C^{-1}r+\eta^T N\eta/2),\\
 &\widehat Z
   \exp\!\left\{
      \xi^T F C^{-1}(\theta+z)+\theta^T C^{-1}r
       +r^T C^{-1}z+r^T C^{-1}r/2\right\}
                         \Phi(\Psi;\theta+r+z).
 \end{aligned}                                                     \tag{1}
$$
Indeed Block (2) uses all the mixed forms between
the indicated slots. The combined correction cancels
the $\xi$ self form, the square of the mark is zero,
and centering the output as specified deletes the
$z$ half form and the $\theta,z$ form. A mixed block
has coefficient one by skew transpose and odd
interchange. We also allow deletion of either mixed
output block with the elementary rows as in Contacts
§3. No exchange is made between a centered letter
and the ordinary and equation rows at this step.
Saturation uses $\theta+r+z$ on the kernel lines in
the last factor, with their prescribed minors and
order on every occupied component. Field order uses
$(-1)^{k(k-1)/2}$ once on the entire list of $k$
odd labels.

Take the coefficient of the mark and of any fixed
elementary word, keeping the output vector. Denote
by $\nu_U$ its measure on $(W,A)$ with history
integration $d\mu$ divided by the vacuum $\mathcal Z$.
Write $\nu_{U,t,N}$ for the corresponding marginal on
$A$ with the mark alone, i.e. the left side inside
the norm of Suffix (1), and $H$ for product probability
Haar on fine fundamental links. Extract the same
elementary coefficient from the first factor below
and restore the permutation into the requested order.
For each such coefficient, in variation for the
exterior Hilbert norm,
$$
 \boxed{\displaystyle
  \left\|\nu_U-W_*(\widehat Z\,dH)\otimes\nu_{U,t,N}
          \right\|_{\rm TV}
       \le C_{t,d}\exp(-c\,y^{1/5}\log y).}                       \tag{2}
$$
Constants can depend on the fixed list, geometry and
the bounds of Force. The change upon deleting any of
the direct elementary incidences
$\xi^T FC^{-1}\theta,\theta^TC^{-1}r$ in (1)
is at most $C_{\epsilon,t,d}a^{1/2-\epsilon}$
for each $\epsilon>0$. In particular (2) holds
with the direct incidences present.

## 2. Paths and local coefficients

First use the two truncations of Force §2. Their
removal costs $C e^{-c y^2}$, including any fixed
powers of $1/a$ for site sums, output and contact
operations, by that proof. Every individual term of
the expanded truncated $U$ has at most one centered
coordinate, and its gauge positions fit in a bounded
number of windows of radius $C\lceil y^2\rceil$.
The sum of its absolute coefficient bounds, including
all positions, costs only a fixed power of $M$.
After a direct incidence at a specified coordinate
the cost is at most $C_\epsilon a^{-1/2-\epsilon}$
by Force §2, counting all possible roots of a
displaced chain. If there is no incidence, at a
fixed bounded list of additional coordinates use
Force (2) before projection at cost
$C_\epsilon a^{-1-\epsilon}$. Throughout the proof
fixed powers of $1+y$ and finitely many losses with
arbitrarily small exponent can be included in one
$a^{-\epsilon}$ by using smaller exponents first.

Set aside both $\widehat Z$ and
$\exp(r^TC^{-1}r/2)$. These are functions of $W$.
In fact on an intersection of cells the descent
through the smaller one cancels in the charge
pairing by orthogonality, including its common
spin lift. For the smaller side $b$ in bonds
the three multipliers in Block (3) are
$a^4 b^4$, $a^4 b^4 a(b-1)/2$ for two noisy rows,
and $a^5 b^4$. The connector uses the smaller
fixed grid. In particular the first polynomial
has bounded coefficients and the second differs
from one by $O(a)$.

Use the least remaining fixed width $u_0$ to split
all other rows, retaining the connectors in $W$ on
the left as in Joint §3. There are finitely many
such cells. Write $m$ for the number of remaining
elementary paths. At each path endpoint use the
following powers of $a$, including Retained (7)
for an output hit, and keeping the preceding cost
of $U$ separate.
$$
 \begin{array}{c|ccccc}
 &r\text{ in }\Phi&\theta,r&\xi,\theta&r,z&\xi,z\\ \hline
 \text{exponent}&5/2&5/2&3/2&5&4
 \end{array}                                                       \tag{3}
$$
Here $z$ in the table is the output column.
The first two underlying site weights follow
from Family (1) at $b=u/a$, namely
$u^{5/2}b^{-5/2}=a^{5/2}$ and
$u^{3/2}b^{-3/2}=a^{3/2}$. At most one path
can hit $\theta$.

Use the availability test of Paths §1 with
$D_*=\lceil y^6\rceil$ and the fixed measured
walks, connectors and corners. At fixed endpoints
of all paths, an available one has a stretch used
once and free of all other products. Apply Source
§2 to this stretch, expanding $U$ just at this use.
For each term separately exclude its windows and
the bounded list of coordinates and first-column
windows. The latter have the dependence of Block
§3 at fixed draws. The radius $C\lceil y^2\rceil$
fits within the separation $\lceil y^4\rceil$.
The replacement by one independent fundamental
Haar variable kills the single adjoint entry.
The error can be taken below any fixed power of
$a$ after summing positions, since all expansion
costs were polynomial. This is an estimate on
the retained variables after projection. In
particular the exclusions can be chosen separately
before summing the terms.

For the remaining configurations give every path
weight $a^{5/2}$ at first. A deletion in Paths §2
has at most $Ca^{-1}(1+y)^C$ choices and a cycle of
length $l$ has at most $Ca^{-4}(1+y)^{C_l}$ choices.
Indeed arrows bound each increasing coordinate at
the first endpoint by that at the second plus
$10D_*$. Thus a cycle has diameter at most
$10lD_*$ in the ordinary cube. These powers give
$3/2$ per deletion and $5l/2-4$ per cycle. As
in Joint (5) the exponent is at least
$$
                     m/2+\mathbf1_{\{m\ {\rm odd}\}} .             \tag{4}
$$
An odd count includes a deletion or an odd cycle.
At $m=2$ exponent one needs a two-cycle. The
measured walks here have total length at most
$C a^{-1}(1+y)^C$, also with the descents.


## 3. Direct incidences with the force

A $\theta,r$ contact subtracts $1/2$ from (4)
for the summed root at the specified slot. A
$\xi,\theta$ contact subtracts $3/2$, one from
(3) and $1/2$ for that root. A remaining output
hit in (3) adds at least $3/2$. The first contact
therefore leaves exponent at least $1/2$ for
every $m\ge1$. The second leaves at least $1/2$
for $m\ge3$. It also suffices at $m=2$ with an
output hit.

At $m=2$ with the second contact and the other
path in $\Phi$, there is exactly **one** specified
microscopic coordinate left. The incidence
consumed the letter of $U$. At fixed positions all
transports and the truncated root coefficient are
bounded multipliers of the history. Hence Retained
(1) with the empty event list has distance cap
$M_{t,N}=a_t/a$ for this coordinate, even at
coincidence with the root. It supplies
$C_t y^{10^{-9}}(a/a_t)^{3/2-10^{-9}}$.
The total exponent before arbitrarily small losses
is at least $1-10^{-9}$.

It remains to bound the $\xi,\theta$ term at
$m=1$. Its absolute cost at a fixed endpoint
is at most $C_\epsilon a^{1-\epsilon}$ by (3),
Force §2 and Retained (1) on the empty list.
The length bound for the measured walks alone
would lose this gain.

Split the measured walks into their straight
coordinate runs. On each coordinate line split
at the ends of **all** runs on that line, with
the seam cut also included, identifying all
repetitions and reversals. Use the full product
of each resulting interval, composed in the
original order for each walk. Distinct intervals
share no bond. In particular transverse crossings
require no split. Include both representatives at
a seam. The number of ends, including the cell
corners, is at most
$$
                C(1+y)^C(1+\lceil a^{-1/4}\rceil).                 \tag{5}
$$
In fact the grid has at most $4(d/(ah))^4$ edges.
Each fixed polygonal representative has at most
$C(1+\lceil a^{-1/4}\rceil)$ tick steps and four
runs per step, with a bounded number of endpoint
corrections, by Geometry §1. A ternary descent to a
fixed endpoint adds at most four runs per digit.
Any seam crossing adds only a bounded number of
ends per run on the fixed lift. Splitting on a
line creates no new end positions beyond these.

Write $z_1$ for the variable endpoint. Discard all
$z_1$ within $10D_*$ of an end or corner, including
neighboring periodic representatives. Even with
the $C D_*^4$ choices per end the cost from (5)
is at most $C_\epsilon a^{3/4-\epsilon}$. Else
take the last $D_*$ bonds of its monotone path.
For every fixed interval sharing a bond there,
orient the interval in the direction of that
bond on the variable path. The transverse
coordinates of the interval lie within $D_*$
of $z_1$. Its forward end must lie **beyond**
the coordinate of $z_1$ by more than $D_*$.
Indeed the shared bond is within $D_*$ of $z_1$,
and the end is farther than $10D_*$ in maximum
distance. This comparison uses the ordinary
nonwrapping cube of the monotone path and
the split seam representatives. Thus the interval
has a stretch of $D_*$ bonds forward of the
coordinate of $z_1$, unused by the entire variable
path. No other fixed interval uses a bond of that
stretch.

Use Source §2 on this forward stretch. Replacement
of the full interval by an independent Haar product
costs an arbitrarily high power of $a$ after the
exclusions of §2 above. Indeed on the complement
its two remaining pieces multiply Haar on the
left and right, and all uses read this **same**
product or its inverse. Retain the marginal of
all other intervals and of the variable path.
Repeat on the other intervals meeting the last
$D_*$ bonds, at most $D_*$ times. Each replacement
uses the original marginal on the variables still
present. We have made no independence assumption
on the split products. The last $D_*$ bonds of the
variable path are now free for Source §2. Its one
adjoint average is zero. This comparison works
against every bounded Borel function of the
original measured products by composition, with
the whole output retained. Taking the requested
power above all expansion and position costs
proves the direct-incidence assertion.

## 4. The term with two ordinary paths

Suppose $U$ is still inside $\Phi$. Subtract one
from (4) by Force (2), keeping the additional
powers in (3). For $m>0$ this leaves at least
$1/2$ except on a two-cycle with both ordinary
paths in $\Phi$. We treat that term at its
actual weight $a^5$.

As in Source §4 we may keep all ordered pairs
of endpoints within $20D_*$ in the lifted cube.
Every omitted configuration already has the
available or deletion estimate. Pairs in different
cells cost at most $Ca^{-3}(1+y)^C$ choices by the
boundary strip, and those within $100D_*$ of the
measured walks or corners at most
$Ca^{-1}(1+y)^C$ choices. After the weight and
Force (2) these losses are bounded by
$C_\epsilon a^{1-\epsilon}$. In the remaining cell
use the last common vertex $v$ and the two suffix
lengths of Suffix §1. The ternary paths do not
rejoin by Source §4. If a suffix has length at
least $D_*$, its last $D_*$ bonds therefore give
the zero mean of §2. Otherwise take the last
$D_*$ bonds of the common prefix, which exists
since the root belongs to the excluded corners.
Use one rotation in both occurrences. In the
real orthonormal adjoint frame the average is
$$
  \int \operatorname{Ad}(g)_{i_0 i}
          \operatorname{Ad}(g)_{j_0 j}\,dg
                  =\delta_{i_0j_0}\delta_{ij}/3 ,                 \tag{6}
$$
where $dg$ is probability Haar and the two deltas
are the color metrics. The two entries use the
same transport direction. Orthogonality removes
the earlier common prefix and the remaining
suffixes give $Q_{v,z_1}^TQ_{v,z_2}$ with their
spin signs. Restore all pairs with both lengths
below $D_*$, including those near measured walks,
with the same error by the preceding count.

The color sum now gives a singlet in a window
of radius $2D_*$, with two prescribed coordinates.
Apply Graph §3 before using the signed estimate
of Suffix (2). Indeed $2D_*+C\lceil y^2\rceil$
is less than $\lfloor a^{-1/100}\rfloor$ eventually.
On expanding the insertion the additional
coordinates, windows and absolute position costs
fit Graph (2)–(3) with a larger fixed power.
The singlet and the full $U$ are covariant in
the output, so the endpoint rotations apply on
the remaining marginal after summation. The
result before restoring the connectors, for cell
side $b=u_0/a$, is
$$
          u_0^5\delta_{i_0j_0}\,W_*H\otimes D_{\alpha\beta}
                    +O_\epsilon(a^{1-\epsilon})                  \tag{7}
$$
in variation, since $a^5=u_0^5 b^{-5}$.
Here $\alpha,\beta$ are the ordered spins and
$D_{\alpha\beta}$ is precisely the measure
of Suffix §1. The remaining factors of $W$ act
after this projection. Suffix (2) now bounds (7)
by the right side of (2).

At $m=0$ apply Graph §3 to $U$ alone, with the
same window and polynomial checks. This gives
$W_*H\otimes\nu_{U,t,N}$ to any requested power
of $a$. By Suffix (1) the discarded part of the
ordinary half form thus costs at most
$C_\epsilon a^{1-\epsilon}$ after projection.
Restore $\widehat Z$, the connectors and the
permutation signs. This proves (2), since
$\log(1/a)$ grows linearly in $y$.

Finally (2) allows the ordered operators of
Products at fixed $t$ on **all** the output
coefficients, as in Contacts §3. Their norms
are bounded there for each fixed list, including
the local subtractions, with constants depending
on $t,d$. This includes the actual subsequent
columns and projections. It does not imply a
uniform bound in a moving $t$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
