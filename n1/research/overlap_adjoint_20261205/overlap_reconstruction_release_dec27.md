# A microscopic Ward insertion beside several growing windows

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

Use November §§7, 10–12, 118–120, 126–127 with the hypotheses of the following estimates.

* [Mixed (1)–(4)](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Block §§2–3](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Breaking (1)–(10), (16)–(16a)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts §§1–2](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Force §§1–2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Transport (1)–(2)](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Rough §§1–2](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Support (1)–(5)](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Curvature (6)–(9)](overlap_equation_curvature_dec27.md)
  **0e836e7dd081b9be914b7d5d1250124e2c7264eb**.
* [Rows §§1–2](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(5)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (6)–(7), (12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Sizes §§1–2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Rotation §4](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Raw §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Adjoint §2](overlap_mixed_local_dec25.md)
  **ee580bd14008d212d859b2cb245fc6e5402b19e1**.
* [Reading §§1–2](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Graph (1)–(3)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Fixed limits §1](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.


## 1. Estimate on the measured coefficient

Fix a sufficiently large selected period $d$ and a
sufficiently large fixed output level $t$. Keep the
entire centered output on all the sites at $t$ and
the gauge history from $t$ through zero. Write
$A$ for these latter arguments. Use $a=a_N$,
$m_r=a_0/a_r$, $M=m_N$, $H_r=M/m_r$,
$y=x_N=x+(11/(3\pi^2))\log M$,
$b_r=\lceil(\log x_r)^2\rceil$ and the other units
of Flags. Take the microscopic row $U$ in Force §1,
or also the full gauge equation or sixth breaking
term in the same units, including **both** linear
terms of the differentiated occupied vector. Here
the full rows and the six parts are centered as in
Rows and Breaking, with the common multiplier
$Z_N=k_1/(a_N\Lambda_N)$. Use either spin, the two
separate charges or both. The common neutral root
mask of Rough §2 is allowed on the indicated entire
site rows, as is its complement. Keep the original
smooth profiles in bounded sets there.

Use a fixed finite number of additional microscopic
insertions. Each is a gauge singlet on a window of
radius at most $y^B$ in fine units for any fixed
$B>0$, with a prescribed center. It may consist of
bounded Borel coefficients of the links and a bounded
number of original centered letters or their canonical
adjoints. Include the entire window in its support.
Use the ordered product with $U$ in any fixed place.
Require the sum of absolute coefficient suprema of
each insertion, including spin, color and coordinate
choices, to be at most one. By linearity one may
multiply by the costs on other lists. Include its
parity and the actual order in the source convention
of Marks. For each additional insertion take a definite
parity. The windows can overlap or coincide. No
minimum distance to the row is imposed. There is no
claim about an arbitrary bounded function coupling
distant windows without a product expansion.

Let $I$ denote this extra list and let $p$ be its
total parity, zero for even, one for odd.
Write $\nu(U;I)$ for the resulting coefficient
measure on $A$ in vacuum units, with the exterior
Hilbert norm. Then for every $\delta>0$
$$
 \boxed{\displaystyle
      \|\nu(U;I)\|_{\rm TV}
            \le C_\delta\exp(C_\delta y^\delta)\,M^{p/2}.}         \tag{1}
$$
The constants are independent of the positions
and the functions subject to these bounds. One
can also keep the measured products $W$ of Graph
on the left. In that assertion the additional
windows read only the specified **fine** data.
For instance a bounded number of short adjoint
paths of lengths at most $y^B$ can occur with
their incident slots after local color contraction.

The gain for $p=0$ matters even when just two
original slots form a singlet. An estimate before
integration of the fine links with a further factor
$M$ would use up the full gain from a pair of short
suffixes in a measured cell. Here no straight run
in such a suffix needs to be long, or to avoid
other occurrences.

## 2. Single row at an ancestor

Write $G_r$ for the singleton increment of $U$
after integrating from $N$ to $r$ in the absence
of $I$. It includes the regular exponent and
the exceptional packing increments. The scalar
extraction is zero by parity. For a site $o$ of
the lattice at $r$ use **all** microscopic roots
having this ancestor and keep their original
profile values. Use $G_r(o)$ for this part.
In the sum of the two costs at one anchor of
Products, with any prescribed fixed cover reserve,
$$
                \|G_r(o)\|\le C_\delta e^{C_\delta y^\delta}
                                                  m_r^{1/2}       \tag{2}
$$
for $t\le r<N$. We recall why the bound uses no
fixed positive loss in a power of $M$.

Include the reserve among the requested outputs
of Columns (2), Step and Marks. It suffices to use
the stronger output on the **last** step to $r$,
keeping the ordinary input there. In the
charge-minus channel for plus spin, use the
column decomposition of Breaking (4)–(7) before
changing the position of a profile derivative.
For a unit bare vector the product of column
matrices from $N$ to $r$ costs at most
$$
        H_r^{-1/2}\frac{h_r t_r}{h_Nt_N}
                                      e^{C S_N^{1/2}}             \tag{3}
$$
by Transport (1). Here $h_r,t_r$ are the slot
and connection units. The initial reading and
initial zero-reading part have the cost of
Breaking, Lemma 1, including the two stencils
of Curvature. The level dependence in this
initial estimate fits in $C_\delta e^{C_\delta
y^\delta}$ by Step. At the first push one may
instead estimate the whole output and start
the splitting at $N-1$, paying the omitted
ratio by Step (3). This covers hard masks
and the actual differentiated face. At each
successive step the part still without readings
gains at most $L^{-3/2+1/10}$ by Breaking (5),
including subtraction of the output column,
where $L$ is that step's ratio. Its regenerated
reading costs the same order. Apply (3) on
the remaining interval to each regenerated
reading with the corresponding end units.
The sum costs at most
$$
    C_\delta e^{C_\delta y^\delta}H_r^{-1/2}
        \sum_{\substack{j\ge0\\\mathrm{steps}}}3^{-9j/10}
$$
before the multiplier. Here Step pays for the
two endpoint units, with $S_N^{1/2}\le C_\delta
y^\delta$. The multiplier costs at most
$C_\delta M^{1/2}e^{C_\delta y^\delta}$ by
Force §2. For a current on the test derivative
its initial size in these units is smaller by
$a_N$ and one can equivalently use the two
profile coordinates of (3). For the individual
current on a derivative the full field column
of weight $7/2$ has forward growth $H_r^{1/2}$
with the same exponential allowance by Force
(5) and the interval bound used there. Its
starting size $C_\delta M^{-1/2}e^{C_\delta
y^\delta}$ thus also suffices. The good and
failed site tests of Rough are made before
the common charge-minus decomposition.

For the other charge only the two equations
or their signed copies occur in the site
rows. Use Breaking (16a) and Support (5),
separately on the full and failed rows.
The effective weight-$7/2$ coefficient is
at most $C_d M^{-2+1/10}$ by taking both
exponent losses below $1/50$. Its forward
growth costs at most $C H_r^{1/2+1/10}$.
The part left over costs at most
$C_\delta e^{C_\delta y^\delta} H_r^{-3/2+1/10}$
by the zero-reading estimate there. Multiplying
these two estimates by the same bound on $Z_N$
proves (2) as well. This use of (16a) needs
the selected periods and the full signed mask.
The reflected argument uses the exchanged
charges. All these estimates are on arrays
whose single distinguished site has been
transported to its parent at each merger, as
specified before Breaking (3). It is essential
that a whole group of children enter before
its parent is selected.


## 3. Separation before taking the variation

Fix $0<\tau<\min(1,\delta)$ and put $T=\exp(y^\tau)$.
Use periodic maximum distance in site units on each
lattice. For a level $t<s<N$ with $m_s\ge T$ consider
one site $o$ whose distance to every ancestor of a
window center at $s$ exceeds $T$. Let $D_s$ be the
ball about $o$ of radius $R=\lceil y^K\rceil$ for a
sufficiently large **fixed** $K$. Use $1-F_s$ of Flags
for this ball, i.e. require no flag there. We can also
require failures $F_l$ in any such balls at coarser
levels $l$ with $m_l\ge T$, using their product $\chi$
and sum $\mathcal S$ of Mixed §1. The summand at $o$
includes all descendants as in §2. We claim the
following replacement with an error in variation
on $A$ at most $C e^{-y^2}$ in vacuum units.

* Omit the whole group of bare $U$ terms of $o$,
  retaining every other insertion on the original
  histories. At $s$, act on the resulting ket by
  $E_P$ of the **regular** part of $G_s(o)$.
  Here $P$ is the actual independent reference at
  $s$ in Integrand. Keep both $\chi$ and $1-F_s$
  and the exterior source order.

The variation in this assertion is taken after
integration through $t$. We give the argument
because a replacement in the absolute microscopic
integral would have no such justification.

**Small radii through the first push.** Use one
square-zero label for the group and one per other
window. Give all the labels radius $\exp(-y^P)$,
where in this radius alone $P$ denotes a fixed
large positive integer. Take $P>4$ first, sufficiently
large in terms of $B$ and the fixed list, then
$K>P+3$. Source signs and Wick contractions within
and between the lists are those of the original
ordered word. In particular when forming a coefficient
use the subword on each selected set of occurrences
in its induced order. The permutation from a product
of disjoint subwords to the prescribed order has the
same sign on the odd sources and the corresponding
uncontracted lists after including the signs of the
ordered pairings. Equivalently use the ordered Wick
expansion first and group its connected components
with their sources. Swapping two full components
including sources costs sign one. This does not
commute $X$ past $X^\dagger$ without its contraction.

Through the first push the total marked cost, including
the new scalar, is at most $y^{-6}$ at these radii,
with cover exponent at least four. Here are the details
of the dependence on the windows.

1. Give one window the union of its lattice box with
   the incident link ends and a connected cover of this
   union, regardless of the argument actually read.
   There are at most $C(1+y^B)^4$ sites and links
   up to constant enlargement. A payload with this
   support is a single vertex, as in Block §2. One
   can enlarge by the first-step slice trees as well,
   at cost at most a fixed power of $y$ in the
   number of sites by Step (3). Use the full gauge
   tensor before the tree change. Because the
   insertion is a singlet, the site frames cancel
   against the transformations of its slots. In
   tree gauge the prescribed function reads the
   raw slice links, with tree links fixed. Its norm
   is bounded up to a fixed factor for the open
   coordinates. The estimate is made on components
   of that tensor, without assigning singlet
   covariance to a single color entry.
2. Hold all the non-tree arguments of the windows
   as in Local §2, taking the **union** for repeated
   arguments. The Jacobians cancel for that very
   set. The density bound through six derivatives
   uses moments through degree twelve there. Its
   powers of the number of held arguments, of the
   support and of the fixed-ratio constants fit
   within $\exp(y^{P-1})$ including the cover.
   Indeed even a fixed power of $y$ per held link
   fits by first choosing $P$ large. Frozen
   arguments use the value bound. A possible choice
   of regular and frozen branches on the enlarged
   box costs at most this same allowance after
   increasing $P$. The other components use their
   ordinary hits as in Block (5). In particular no
   derivative of a Borel test, and no regularity
   of its discontinuity set, is used.
3. For a fixed number of slots, the raw rule of
   Marks §2, Raw and Adjoint §2 uses the same
   ordered sender and receiver estimates on these
   lists. One may keep a separate list per raw
   vertex and per signed type, increasing the
   first-step constant for each of the bounded
   number of raw slots. For example the row sum
   into the later distinct unmarked slots is
   unchanged, and the other possible raw receivers
   are at most the fixed total count. Equal
   coordinates inside a list can first be reduced
   by the canonical anticommutators. A deletion
   retains both positions in the covering data.
   At the output the formal slots are again
   distinct. For the group of $U$ use Breaking,
   Lemma 1, with the undivided derivative on
   the incident face as in Force §2. This uses
   the **original** insertion in the marked
   integral. A factor from a chain of length $l$
   still has the spare exponential on $l$, since
   the cover of the union costs only the box
   allowances above times $\exp(C(1+l/b_N))$.
   The fixed slot count includes the cubic term.
   The entire bare root count and normalizations
   use at most another $M^{C}$.

The bounds just described use the rooted sums of
Sizes (2) and Marks, including restoration of exclusions.
The fixed many distinguished occurrences cost at most
$\exp(C y^{P-1})$ before radii. This proves the stated
smallness. A vertex depending at once on a window and
on a face of the group is counted with **both** labels.
This convention includes an exceptional term from
merging the raw failure with a marked entry.

**Terms with a joint label.** At all subsequent
steps through $s$ use Flags (5) without inspection.
The total sum with exponent two stays at most $y^{-5}$
including accumulated scalars. One has exponent four
on the output of each individual step by reserving
that exponent in Sizes and Marks before choosing
ratios. Only exponent two is needed as input to
the next step. Every marked entry contains the
iterated parents of its label positions by Sizes §2.
For a new extracted number keep this support on the
step of its extraction. At $r\ge s$ any descendant
of $o$ and any descendant of the indicated other
ancestor have distance at least
$$
                      (T-1)m_r/m_s .
$$
Indeed the centered descendant blocks have side
$m_r/m_s$ in sites, also across the periodic cut.
Thus any entry bearing the group and at least one
other label has cover size at least $cT/b_N$.
This applies directly to the remaining increments
at $s$ and to each scalar generated on the way.
A previously extracted scalar multiplies the
exponential from outside and need not be assigned
a new support. Dropping these joint increments
and joint scalar summands at $s$ costs at most
$C y e^{-c T/b_N}$ in the scaled exponent-two
sum. The Lipschitz estimate Flags (2), with its
range extended by Mixed §1, pays for this change
through the remaining integrations and all the
specified tests. The discarded regular terms
are removed with their scalar differences, grouped
by labels so that symmetry and the short scalar
zeros persist.

**Packing and the remaining action.** The group
label occurs only once. Its pure exceptional
increment at $s$ need not multiply the full
packing. However, in calculating the clean
coefficient, every such entry with assigned
set meeting $D_s$ can be omitted exactly by
Flags (3) at $z_s=1$. Equivalently all packings
using it vanish on that test. Each remaining
exceptional entry bearing the group has an
assigned flag outside $D_s$ and contains $o$.
Its cover size is at least $cR/b_s$. The total
scaled deletion cost at exponent two is at most
$C e^{-cR/b_s}$. Apply the same difference
estimate with the clean test still present.
In both estimates the cost of undoing all radii
is $\exp((1+|I|)y^P)$, with $|I|$ here the
number of windows. The two errors together are
at most $C e^{-y^2}$. This calculation estimates
the difference in the whole exponential times
packing, including every product with the
window terms. No packing coefficient is divided out.

Only the pure regular increment of the group
remains. With its source it is even and its
square vanishes. Its exponential therefore
acts at this coefficient by multiplication
on the polynomial of all the other insertions.
The evaluation at $P$ preserves this product,
since the projected excitations have zero
mutual anticommutators by Integrand (1).
The coefficient without the group is precisely
the conditional ket with the original other
insertions, by setting the group source to
zero **before** integrating. At fixed links
and tags at $s$ the action by $E_P$ is linear
and commutes with this preceding conditional
integration. This proves the replacement.
In particular the action is now on the original
histories, even on terms with zero vacuum
coordinate.


## 4. First eligible ancestor and first clean ball

Call a site at $r$ eligible if $m_r\ge T$ and
its distance to every window center transported
to $r$ exceeds $T$. By the centered block
inequality in §3, eligibility persists to every
child for large $N$. Let $r_0$ be the first
level with $m_{r_0}\ge T$. Then $t<r_0<N$ and
$m_{r_0}<T L_{r_0}$. The number of first
eligible sites at a level $r$ satisfies
$$
                   C_{d,I}(1+T)^4 L_r^4                            \tag{4}
$$
as an upper bound. At $r_0$ count the entire
lattice. Later the parent must have been
within $T$ of one of the indicated centers.
The number of leaves never eligible is at
most $C_I(1+T)^4$. These counts include the
empty list, when only the first level is used.

Start at one first eligible site at $r$.
On its descendants at $s\ge r$, use the
successive balls of §3 on the ancestry and
write $F_l$ for their failure indicators.
At a fixed microscopic leaf the identity is
$$
 1=\sum_{\substack{r\le s<N\\\mathrm{levels}}}
       (1-F_s)\prod_{\substack{r\le l<s\\\mathrm{levels}}}F_l
      +\prod_{\substack{r\le l<N\\\mathrm{levels}}}F_l .             \tag{5}
$$
At a given $s<N$ the multiplier in the summand
is identical on every leaf of the site at $s$.
Sum those leaves **first**. Section 3 therefore
applies with the whole singleton of (2).
For a monomial with $k$ slots in its regular
array one has $k$ odd. Expand the other insertions
at the fine end. After taking absolute values,
the extra coefficients and the final clean
indicator can be discarded in Mixed (2).
Reserve the exponent $C_0$ of that estimate
in (2) of this note. Indeed a term of cover
$n$ at $s$ has its coefficient charged with
at least $e^{C_0 n}h_s^k$ there before summation.
The extra factor $2^{-k}$ in Mixed (2) can
be kept on each degree. Thus the main term
for this site costs at most
$$
 C_\delta y^C e^{C_\delta y^\delta}
    m_s^{\,1/2-7(1-p)/5}
       \exp\left(-2
          \sum_{\substack{r\le l<s\\\mathrm{levels}}}S_l^{3/2}\right).
                                                                    \tag{6}
$$
The powers here are $-9/10$ for $p=0$ and
$1/2$ for $p=1$.

The last term of (5) has (6) at $s=N$,
apart from a summable cutoff error. We
supply the endpoint detail. Use the truncated
chain and face of Force §2 on these leaves
only. Their coefficient cost per root is
$C_\delta e^{C_\delta y^\delta}M^{1/2}$.
This holds also for the cubic and one-slot
derivatives by the same block sums of
Breaking, Lemma 1, with the extra fixed
slot count and trace. For the ordered list
of all remaining microscopic letters apply
the microscopic part of Mixed §§2–3 with
no second insertion. Namely first move
canonical adjoints to the left, using their
ordered deletions and Retained (7) on the
survivors. For the centered list use the
positive complementary readings and paired
insertions at radius $y^{-8}$, giving total
at most $y^{-6}$ after the first step.
Make the inspections starting **at** $N-1$,
if prescribed, using Flags (5)–(6) and
Mixed (4). When this list is odd one factor
retains charge two and gives
$(m_t L_N/M)^{14/5}$ before its square root.
If oddness was carried by a surviving
adjoint, its column gives at least the
required decay instead. The reciprocal
radii, $L_N^{7/5}$ and the fixed final
units fit in $C_{t,d} y^C$. This proves
(6) with the last failure included. Use
the same proof with no failures for
never eligible leaves.

In removing the truncations on these leaves
one can drop all restrictions in the absolute
estimates of Force §2. After commuting adjoints,
a changed face is still the one positive
replacement there. Its argument applies to
the fixed number of remaining coordinates.
The chain tails use the absolute block bound
also for a single differentiated block,
pair of ends or trace. Counting all the
microscopic roots and allowing fixed powers
of $M$ leaves $C e^{-c y^2}$ in total.
The errors in §3 sum to at most
$C y M^4 e^{-y^2}$, even counting every site
at every level.

For each first eligible site the descendant
count at $s$ is $(m_s/m_r)^4$. On the given
range $x_l\ge c y^\tau$ and by Step (3)
$$
          L_{l+1}^{4}\exp(-2 S_l^{3/2})\le 1/2                      \tag{7}
$$
eventually, uniformly. Each generation of
descendants is paid by the preceding failure.
The sum of the products in (7), including
the empty product, is at most two. The
remaining power of $m_s$ in (6) costs at
most $M^{p/2}$. Finally (4) summed over at
most $C y$ levels and the never eligible
count together cost at most
$C y^C\exp(4y^\tau)$, absorbed by the
allowance in (1). This proves (1) for $A$.

For the joint assertion return to the original
microscopic expression without any tests of
(5). Remove the same two tails as just proved.
Expand its fixed number of coordinates, using
Retained (7) for any remaining adjoint columns.
A column at fixed first output and choices
has only its first-step window as extra
dependence, as in Graph §2. The truncated
row adds a bounded number of windows of
radius at most $C(1+y^2+b_N)$ and coefficient
cost polynomial in $M$ in the sum over all
terms. Hence Graph (2) holds, since also
$y^B<a^{-1/100}$ eventually. Gauge covariance
holds for the full coefficient before taking
its components. Graph §3 gives the independent
Haar image times the marginal on $A$, up to
$C_P a^P$ in variation for every fixed $P>0$.
Taking the product with a probability measure
preserves the variation bound. Restoring the
tails proves the remaining assertion. This
last comparison does not keep a new reading
of the gauge variables at a moving level.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
