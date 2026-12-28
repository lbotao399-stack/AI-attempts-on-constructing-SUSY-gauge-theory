# The measured gauge equation on the entire centered output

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

* [Groups (1)–(4), input 6c308157031f8c1888fb933c686f4c970a964166](overlap_equation_groups_dec27.md)
  **fb03f551e801c4294378a842577be1d21799a112**.
* [Release (1), §§3–4](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Cells (1)–(7)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Force §§1–2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits (1)–(7)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Incidence (1)–(6)](overlap_absolute_incidence_dec27.md)
  **e70debad426b8097ac39889fa02a54cab85f3ee5**.
* [Gauge (1), (7)](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Retained (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Source §§2, 4](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Graph §§1–3](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Paths §§1–2](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Joint §3](overlap_coincident_marks_joint_dec26.md)
  **a3348140cdf037f67baf19cd973978ded77665be**.
* [Products (12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Hybrid §4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.

## 1. Factorization without a gap between supports

Use Cells §1 at a sufficiently large fixed selected
period $d$ and sufficiently large fixed observation
level $t$. Keep the **whole** exterior output at $t$
and its gauge history $A$ through level zero. Use the
measured products $W$ of Cells, with the same moving
grid, descents, polygons, reversals, subdivisions and
repetitions. Take any fixed finite list of the ordinary,
noisy and corrected equation rows there at positive
fixed nested physical widths. Include either choice
of the mixed output blocks of Cells (1). Keep all
the shared draws.

Write $\nu(U)$ for the coefficient measure on $(W,A)$
with one centered microscopic row $U$ of Release §1
in its original units. This includes the full normalized
gauge equation $Z_N\sigma\mathcal E_2$ and the sixth
part $Z_N\sigma b_{\rm overlap}$ with their one-letter
terms. Here $Z_N=k_1/(a_N\Lambda_N)$ and $\sigma$
is one, the common root mask or its complement as in
Gauge §1. Let $\nu^0(U)$ suppress only the direct
incidences of elementary slots with $U$ as in Hits (5).
Denote the output measure with $U$ alone by
$\nu_{U,t,N}$ as in Cells. Use $H$ for product
probability Haar on the fine links and $\widehat Z$
for the elementary polynomial in Cells (1). Products
below are extracted in the prescribed order. Take
total variation in the exterior Hilbert norm,
$a=a_N$, $M=a_0/a$ and $y=x_N$.

For each fixed coefficient,
$$
 \boxed{\displaystyle
   \|\nu^0(U)-W_*(\widehat Z\,dH)\otimes\nu_{U,t,N}\|_{\rm TV}
          \le C_{t,d} a^{1/2}.}                                  \tag{1}
$$
For the original insertions, with the signed cubic
$\mathcal Q$ of Hits (1) on the original links,
$$
 \begin{aligned}
 \|\nu(Z_N\sigma\mathcal E_2)+\nu(\sigma\mathcal Q)
   -W_*(\widehat Z\,dH)\otimes\nu_{Z_N\sigma\mathcal E_2,t,N}\|_{\rm TV}
       &\le C_{t,d} e^{-c y^{1/5}\log y},\\
 \|\nu(Z_N\sigma b_{\rm overlap})-\nu(\sigma\mathcal Q)
   -W_*(\widehat Z\,dH)\otimes\nu_{Z_N\sigma b_{\rm overlap},t,N}\|_{\rm TV}
       &\le C_{t,d} e^{-c y^{1/5}\log y}.                          \tag{2}
 \end{aligned}
$$
Omitting the displayed triple in either comparison
costs at most $C_{t,d}/\sqrt{\beta_N}$ by Incidence
(4), where $\beta_N$ is the top inverse coupling
before the collar shift. In (2) either spin and the
charge components use their own projections before
the shifts. The factor $\nu_{U,t,N}$ keeps its
contacts at the retained sites.

## 2. Counts with the summed root

Remove the two tails of Force §2 as in Groups §2.
All estimates used to reinsert them allow the fixed
site and coefficient powers. In Cells (1) and Hits
(5), set aside $\widehat Z$ and the ordinary half form
$\exp(r^T C^{-1}r/2)$. Here $r$ is the ordinary
column and $C$ the charge matrix. Both polynomials
are functions of $W$ with bounded coefficients and
the latter differs from one by $O(a)$ by Cells §2.
Split at the smallest requested fixed width, with
all connectors in $W$. Count the remaining $m$
paths. Say $k$ of them hit the output via the two
mixed blocks with the output column $z$ in Cells
(1). The $m-k$ other paths are ordinary entries
in the centered word. In particular a mixed block
is already an exterior factor on the output.
It requires no commutation through $U$.

The weights for the ordinary entry and the two
mixed blocks $r,z$ and $\xi,z$, with $\xi$ the
equation source, are respectively
$$
                         a^{5/2},\qquad a^5,\qquad a^4              \tag{3}
$$
up to $C_{\epsilon,t,d}a^{-\epsilon}$ at any
$\epsilon>0$. These are Cells (3), using Retained
(7) on the actual column before taking the norm.
The norm of exterior multiplication is at most
the norm of the column. At fixed positions take
the remaining coefficient in Groups (4) with
$|I|=m-k$. The path matrices and measured tests
are bounded multipliers there.

Put $D_*=\lceil y^6\rceil$. On an available path
of Paths §1 use the zero Haar mean of the one
adjoint entry. As in Cells §2, Source §2 applies
term by term, with the bounded number of coordinates,
first-column windows and the truncated root window
excluded. All expansions have polynomial cost in
$M$. Take the replacement power above this cost
including all position counts. The same reasoning
will apply to every unused stretch below. All
variations are on the preserved arguments after
projection. Every repetition uses the same Haar
variable and every reversal its inverse.

For a remaining record system of Paths §2 let
$j$ be the number of deleted vertices and $l$
the length of a surviving cycle. For each deletion
there are at most $C a^{-1}(1+y)^C$ choices.
For each cycle there are at most $C a^{-4}(1+y)^C$
choices since its endpoints have diameter at most
$10lD_*$ in the ordinary cube. The exponent of $a$
from the weights and counts is at least
$$
 \begin{aligned}
 \tfrac32 j+\sum_{\substack{\mathrm{cycles}\\\mathrm{length}\ l}}
                      (5l/2-4)+3k/2
   &=m/2+j+
         2\sum_{\substack{\mathrm{cycles}\\\mathrm{length}\ l}}
                                  (l-2)+3k/2.                    \tag{4}
 \end{aligned}
$$
Subtract $3/2$ for $m-k$ odd or $3$ for $m-k$
even, with the further loss $10^{-6}+\epsilon$
of Groups (4). All fixed powers of $1+y$ and
arbitrarily small losses in (3) can be included
by increasing $\epsilon$.

For $m\ge2$ and $k\ge2$, (4) is at least four.
For $k=1$ and $m$ even it is at least $5/2$
and the subtraction is $3/2$. For $k=1$ and
$m\ge3$ odd it is at least four, since an odd
$m$ requires a deletion or an odd cycle. For
$k=0$ and $m\ge3$ odd it is at least $5/2$
and the subtraction is $3/2$. Each case leaves
at least $1-10^{-6}-\epsilon$.

For $m=1$ the end count of Cells §3 gives at most
$C a^{-1/4}(1+y)^C$ positions, up to arbitrary-power
error. The sole change in its proof is the larger
polynomial cost on expanding the row. In the case
$k=0$ the power left is $5/2-1/4-3/2=3/4$ before
losses. For $k=1$ it is $4-1/4-3=3/4$.

There remain $k=0$ and positive even $m$. In (4)
a power at least four suffices. For $m\ge8$ this
is automatic. For $m=4,6$ the only smaller power
comes from disjoint two-cycles covering the list.
For $m=2$ we also have to treat two deletions.

## 3. Two distant endpoints

Take $m=2$ and endpoints at maximum distance
greater than $100D_*$ in the ordinary cube.
Choose the endpoint with larger sum of the four
coordinates, breaking ties arbitrarily. No part
of the other path lies within $4D_*$ of it.
Indeed each coordinate of the other endpoint
would then be at least the corresponding chosen
coordinate minus $4D_*$. The comparison of sums
forces every excess to be at most $12D_*$,
contradicting the separation.

Split the measured intervals on each line as
in Cells §3, with both seam representatives.
Include all cell corners. If the chosen endpoint
is within $10D_*$ of any such end, its count is
at most $C a^{-1/4}(1+y)^C$ by Cells (5).
At this position the other path is unavailable,
so has at most $C a^{-1}(1+y)^C$ choices by
Paths §2, including approach to the chosen path.
The power before losses is
$$
                         5-1/4-1-3=3/4.                           \tag{5}
$$

Otherwise use the last $D_*$ bonds of the chosen
path. Each fixed interval sharing one of them
continues on the forward side past the coordinate
of the chosen endpoint by more than $D_*$,
as in Cells §3. The next $D_*$ bonds on that line
beyond this coordinate are free of the whole chosen
path by monotonicity, free of the other path by
the $4D_*$ observation, and free of the other
fixed intervals by the split. They lie within
$2D_*$ of the chosen endpoint. Replace the fixed
interval product by one independent Haar variable.
Its remaining two pieces preserve Haar on the left
and right. This keeps the original marginal on
the two paths and the remaining measured products.
After at most $D_*$ such replacements the last
$D_*$ bonds give the zero adjoint mean. This
argument depends only on the fixed endpoints and
handles arbitrary bounded Borel tests of $W$.

## 4. One, two or three nearby pairs

Use §3 to keep pairs at distance at most $100D_*$
for $m=2$. For $m=4,6$ each two-cycle already has
diameter at most $20D_*$. Work at fixed pairing and
at fixed positions. Set $q=m/2\in\{1,2,3\}$. The
count for all pairs is at most
$C a^{-4q}(1+y)^C$. The following restrictions
each improve this count by three powers of $a$.

* One of the endpoints is within $500D_*$ of a
  measured walk or a cell corner.
* One of the endpoints is within $500D_*$ of a
  path of a **different** pair.

Indeed in the second case first fix all other
pairs. The exceptional endpoint then has at
most $C a^{-1}(1+y)^C$ choices by the length
bound of Paths §2, just as in the first case.
Its partner costs only a polynomial in $1+y$.
The total gain after Groups (4) is at least
$5q-4q+3-3=q$ before losses. Discard these
configurations. No restoration of these
positions in a signed sum will be needed.

Two paths in different split cells share no
bond since the cells partition the sites and
their monotone paths stay inside. For such a
pair use the last $D_*$ bonds of either path,
free of all the other products, with zero mean.
In the same cell the paths do not rejoin by
Source §4. From their last common vertex $v$,
any suffix of length at least $D_*$ gives
the same zero mean. Otherwise the common prefix
has at least $D_*$ bonds since the corner was
excluded. Use the last $D_*$ bonds of that
prefix in both occurrences. They are free of
all products outside this pair. In the real
orthonormal adjoint frame the common Haar
second moment is the orthogonal projection
onto the color metric, with coefficient $1/3$
by Cells (6). Orthogonality removes the earlier
prefix. With $Q_{v,z_i}$ the signed transport
from endpoint $z_i$ to $v$, the local factor
on the two slots is exactly
$$
                        Q_{v,z_1}^{T} Q_{v,z_2} .                 \tag{6}
$$
The transpose uses the adjoint metric. The
external factor is the metric at the corner
divided by three. This includes a zero suffix
and coincident slots. Exchange into the actual
source order carries its full Grassmann sign.

The operations for the other pairs use disjoint
terminal stretches. After each average keep the
original remaining marginal with (6) inside it.
For a subsequent use of Source §2 the earlier
short suffixes can be kept as complementary link
arguments since they lie within $2D_*$ of their
endpoints and outside that stretch. The prefix
average has removed every shared long factor of
that pair. Thus after all averages one has $q$
microscopic singlets of even degree, each in a
window of radius $2D_*$, and the original row.
The sum of coefficient suprema per singlet is
bounded by a fixed color factor. The original
truncated terms can be reassembled here and
their tails restored by Groups §2. The restrictions
in this paragraph depend on endpoints alone.
In particular the root sum is unrestricted.

Apply Release (1) with parity zero, including
$W$, at each such tuple of positions. This
application is after projection and summation
of the row, with the local color sums inside.
For any $0<\delta<1$ it gives at most
$$
             C_\delta (1+y)^C a^{5q-4q}
                              \exp(C_\delta y^\delta)             \tag{7}
$$
in variation on the whole tuple sum for one
pairing. The number of pairings is fixed.
Together with (4) and (5) this bounds every
nonempty path contribution by $C_{t,d} a^{1/2}$.

## 5. Empty list and actual contacts

With $m=0$ use Graph §3 on the summed row alone,
as in the last paragraph of Release §4, to obtain
$W_*H\otimes\nu_{U,t,N}$ to any power. In the
empty-window case Release (1) gives
$\|\nu_{U,t,N}\|_{\rm TV}\le C_\delta
\exp(C_\delta y^\delta)$. Thus the discarded
part of the ordinary half form costs at most
$C_\delta a\exp(C_\delta y^\delta)$ there.
Restore $\widehat Z$, the connectors and the
signed order. This proves (1).

The version of Hits (3) with the exact triple
restores the direct incidences for the sixth row.
For the gauge equation use the equality
$\mathcal E_2=G_W+G_w-b_{\rm overlap}$ of Gauge
(7), with $G_W,G_w$ the two linear forces. The
direct incidences of either force have the bound
of Cells §3. This proves both signs in (2),
with field conversion $(-1)^{l(l-1)/2}$ once
on the entire ordered list of $l$ odd labels.

Finally apply the ordered operators of Products
(12) and Hybrid §4 for any fixed physical polynomial
list at $t$, including its scalar and field terms.
The operator bound is finite at fixed $t,d$ in
the above output norm. This proves (1)–(2) also
with these coincident positions, with constants
depending on the list. The surviving unmeasured
equation on the right may act on every one of
these positions. Gauge (1) at positive separation
does not justify setting this contact to zero.
There is no uniformity claim as $t$ increases.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
