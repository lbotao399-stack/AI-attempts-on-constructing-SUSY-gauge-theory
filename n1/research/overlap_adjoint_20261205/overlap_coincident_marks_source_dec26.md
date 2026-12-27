# The combined microscopic pair at positive source degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §116.5 and the ordered substitutions of Proposition 118.6
and Lemma 118.7 on pp. 954–955, in the actual adjoint estimates
and under the hypotheses just below. Keep the original clover
correction, the two-label bilinear and the number together.

* [Variation (1)–(6)](overlap_coincident_marks_variation_dec26.md)
  **160edd862a88a456cf51389ea0c8aa5386b84e91**.
* [Squares (1)–(10)](overlap_coincident_marks_squares_dec26.md)
  **31f226116b807d4c9c47e16294f860d50a0b0911**.
* [Paired (1)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Paths §§1–3](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Passage §§1–4](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Growing groups (1)–(6)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Block (2)–(4)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Exchange (1)–(8)](overlap_microscopic_marks_exchange_dec26.md)
  **99fcd470bc5b7c7757f1745d07e88af527def71b**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Insertions (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Marked (1)–(7)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Comparison (1)–(4)](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Line §§3–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.

## 1. Degree estimates including the quadratic part

Use the massless adjoint Majorana overlap trajectory of Exchange
with spin antiperiodic on all four axes, periodic SU(2) links,
trivial center background, all saturated words and the one
original vacuum denominator $\mathcal Z$. Take a fixed period
$d$, observation level $s$ and width $u$ with $b=u/a$ for
$a=a_N$. Use exactly the finite odd source $\eta$ of Exchange
on the noisy $\chi_b$. Fix two normalized microscopic currents
of Line in the prescription of Graph (4). Their supports may
coincide, as may the tests. Include any real tilts
$\exp(g\cdot h)$ of Exchange §1, also the noninvariant ones,
with the same uniformity for bounded tests, parameters and
all fixed gauge derivatives. Write $Z(g,\eta;\tau)$ as in
Marked (2) for the two odd marks $\tau_1,\tau_2$ with the
full prescribed centering and contact. Use source order
$\tau_1,\tau_2$ then the ordinary slots.

Let $U_{12}$ be the **coefficient** of $\tau_1\tau_2$
in the following polynomial with the common noise removed:
$$
         \exp(-c_b\eta^TC^{-1}\eta/2)
                     Z(g,\eta;\tau)/\mathcal Z,
          \qquad c_b=(1-1/b)/2 .                                   \tag{1}
$$
Here $C$ is the charge matrix. Write $[\,\cdot\,]_k$ for
ordinary homogeneous degree $k$ with coefficient Hilbert norm.
For every $\epsilon>0$ we have
$$
 \boxed{\displaystyle
  \|[U_{12}]_0\|\le C_0,\qquad
  \|[U_{12}]_k\|\le C_{\epsilon,k} a^{k/2-1-\epsilon}
                                 \quad(k\ge2\text{ even}).}         \tag{2}
$$
Odd degrees vanish. If the two currents use the **same**
chirality of centered letter, the exponent is $k/2-\epsilon$.
Also, for either choice of chiralities, the quadratic term
on two **different cells** has the bound $C_\epsilon a^{1-\epsilon}$.
In the same cell all nontrivial color directions of that term
are bounded in the sense specified in §4. These conclusions
hold before gauge testing in the variation norm on $(W,A)$ of
Graph, with $W$ the indicated measured graph and $A$ the
fixed auxiliary history there. For (1) we use just its gauge
arguments and the empty auxiliary fermion output.

## 2. Passage on a shorter stretch

Write $y=x_N$ of Passage. For use at all the fixed orders in
this proof we first record that Passage (1) holds with
$$
                  D_*=\lceil y^6\rceil,\qquad H=\lceil y^4\rceil    \tag{3}
$$
as stretch and separation, respectively. Indeed in the first
row of Growing groups (1), at ratios below $cH$ a parent
still sees at most one separated group. At larger ratios
the extra hit is at most
$C y^{2+\theta}(cH)^{-\lambda}$,
$\theta=3-2\cdot10^{-9}$ and $\lambda=3-10^{-9}$.
This tends to zero, also after the stated fixed logarithmic
losses. The allowed probe lengths there are still capped by
$y$. The error (5) there now has exponent bounded above by
$-c y^4+C(1+y^2)\log(2+y^2+y)$. It still pays for up to
$y^2$ event penalties at $S_N^{3/2}<y$, the derivative gains,
the fixed-word costs and the bounded-radius exceptions.
The windows of the first step and the $y^{1/32}$ boxes fit.
The same conditional proof therefore gives (2)–(3) of Passage.

For a fixed requested power $P$ the number of segments and
individual reserve bonds of Passage is $O_P(y)$ since
$\log(1/a)\le C y$. A segment requires
$O(C'_j y\log y)$ bonds including its spacings with
$C'_j$ below every fixed positive power of $y$ by the
delay there. Thus the total length needed including
separations and the fixed exclusions is $O_P(y^5)$.
It is smaller than any fixed positive fraction of $D_*$
eventually. The count is below $y^2$. Neither the smooth
reserve estimate nor Fourier inversion in Passage §§3–4
has a further dependence on the stretch length.
This proves the assertion for every fixed $P$.

Consequently at fixed positions of the ordinary sources
we may average any single unused fundamental stretch of
length $D_*$ on an admissible monotone path as in Paths.
More precisely, expand the physical coefficient only on
that use, as in Graph §2. Each term has a bounded number
of original coordinates and windows. Use separate exclusions
on the stretch, with the first radius now below $H$ by the
delay in Growing groups. All errors are measured on the
same retained arguments. Choose $P$ larger than the
absolute polynomial cost and any required powers for the
site sums. The resulting assertion applies to a product
appearing *twice* too, if its value on the two occurrences
is kept as **one** variable and the remaining factors do
not read the selected bonds. There is no independent
averaging of repeated occurrences.

## 3. The contact expansion and the endpoint count

Use Insertions (2), with the current pair centered among
its own slots as in Marked (6)–(7). For a two-slot term in
the initial exponent use two independent original letter
arguments, extract in their prescribed order and sum the
stencil. The terms with ordinary sources are then classified
as follows. All bounds for individual site coefficients allow
the loss $C_\delta a^{-\delta}$ at each fixed occurrence,
for every $\delta>0$.

1. An ordinary fine pair gives $b^{-1} C^{-1}$ on a common
   cell and zero otherwise, since the same transports
   cancel by Blocking. Include its exterior sign and
   remove its two slots. The independent noise has already
   been divided out in (1).
2. Each remaining ordinary slot has its measured path with
   site weight $b^{-5/2}$. If none of these legs is paired
   with the physical marks in the fine contact, the other
   coefficient is precisely the combined centered
   $T_{12}^{\rm ren}$ with the chosen extra coordinates.
   Indeed all internal and mutual physical fine pairings
   have already been removed. In particular there is
   no leftover absolute clover sum for this case.
   Use Variation (2) at fixed sites, costing
   $C_\delta a^{-1-\delta}$. In the same-chirality
   case use its stronger same-charge estimate.
   To justify this last use, the product of the two
   rows has charge two modulo four. Products and
   the comparison preserve this charge on the pair,
   so the possible bilinear consists of slots of the
   same chirality and a scalar is excluded. Equivalently
   apply the last step of Variation §4 with zero
   empty-output mean.
3. If an ordinary slot takes a current in the fine contact,
   include the clover at that site with weight at most
   $C_\delta a^{1/2-\delta}$. The remaining singleton,
   if any, is still summed as one row in the centered
   word with fixed coordinates. Use Paired (1) with
   no passive slots. There is no cost $a^{-1}$ in
   this case.
4. A contact with the starting bilinear uses the weight
   at its one site, bounded by $C_\delta a^{1-\delta}$
   by Variation §4. If one slot is unpaired it is a
   fixed microscopic coordinate at the same site.
   If two ordinary slots take this bilinear, impose
   equality of the two endpoints and keep the one weight.
   Use Paired with just fixed slots. A scalar term
   has no such incidence.

This enumeration is expansion of the common skew contact
form as in Block (2): after cancellation among the marked
letters there are only the ordinary half form and the
ordinary–mark mixed form. Moving the odd sources through
each other gives the ordered signs. In particular dropping
a mixed contact would change the polynomial before any
estimate. The classification counts each term with its
original exterior multiplicity.

Suppose $m$ endpoints remain after step 1. If a path
is available as in Paths, use §2 and the vanishing Haar
mean of the adjoint. All site sums here are bounded by
a fixed power of $1/a$ including the sums of the starting
stencils and scalars by Graph (2). In step 4 a contact
with both bilinear slots has repeated endpoint, so neither
of the two corresponding paths could be chosen as available.
This gives every prescribed positive power after projection
and summation on the available configurations.

On the other configurations retain all $m$ weights
$a^{5/2}$, dropping the extra positive powers of steps
3 and 4 and allowing their fixed losses. Use the arrows and
terminal records of Paths §2. At (3) a polynomial in
$1+y$ suffices for every power of $D_*$, and for the
length and walk counts of the measured graph after
extracting its factor $1/a$. Thus a deletion contributes
at least $5/2-1=3/2$ and a surviving cycle of length
$l\ge2$ contributes at least $5l/2-4\ge l/2$.
Imposing a site equality among the paths cannot increase
this bound. The exponent is at least $m/2$ before the
losses and the cost of the fixed-coordinate reading.
The removed fine pairs contribute $(k-m)/2$. For $m=0$
use the bounded signed reading of the combined pair by
Graph, since the only other factors are the already
summed fine pairs of step 1. This also treats $k=0$.
Allocating the arbitrarily small losses over the fixed
list proves (2), with the stated improvement for the
same chirality. It gives a bound $C_\epsilon a^{k/2-\epsilon}$
in cases 3 and 4 for both chiralities.

At $k=2$ only $m=2$ in step 2 with a two-cycle remains
to be examined. Indeed the other record systems have two
deletions of total exponent three. On a two-cycle the
endpoints $z,z'$ are within $20D_*$ by the lifted
coordinate order in Paths. If they lie in different
cells one lies within $20D_*$ of a boundary face, giving
at most $C a^{-3}(1+y)^C$ ordered pairs, since the fixed
number of cell faces has that site count up to the
polynomial. With the two weights and Variation (2) this
costs $C_\epsilon a^{1-\epsilon}$. This proves the
assertion on different cells, also at the seam.

## 4. The same cell

For sites $z,z'$ of one cell let $v$ be the last vertex
of the common initial path from its root to these sites.
Write $l_z,l_{z'}$ for the two remaining lengths and
$Q_{v,z},Q_{v,z'}$ for the signed adjoint transports to
$v$ along the remaining paths, without any averaging
coefficient. These labels suppress the fixed cell.
Denote by $T_{12;\alpha i z,\beta j z'}^{\rm ren}$ the
centered coefficient of step 2 in §3 with the two
unscaled coordinates in the displayed order, using
spin labels $\alpha,\beta$ and adjoint color labels $i,j$.
It includes the entire combined marked coefficient
but no ordinary fine contact. Use source order throughout.

For this cell define a measure on $A$ by
$$
 \begin{split}
   D_{\alpha\beta}
     =\frac{b^{-5}}{3\mathcal Z}\,
        A_*\left(
       \sum_{\substack{z,z'\ \mathrm{in\ the\ cell}\\
                        \mathrm{ordered\ sites}\\
                          \max(l_z,l_{z'})<D_*}}
       \ \sum_{\substack{i,j\\\mathrm{adjoint\ colors}}}
       (Q_{v,z}^{T} Q_{v,z'})_{ij}\,
       T_{12;\alpha i z,\beta j z'}^{\rm ren}\,d\mu\right).
 \end{split}                                                       \tag{4}
$$
The color matrix is in the original orthonormal adjoint
basis, with its real color metric. The two orientations
in (4) are determined by transport **to** the common
vertex. There is no complex conjugation on the two
fermion rows. Use $H_{\rm Haar}$ for product probability
Haar on fine fundamental links. Then the component of
$[U_{12}]_2$ on this cell, before the tilt, with color
labels $i_0,j_0$ at the root, satisfies
$$
 \boxed{\displaystyle
   [U_{12}]_{2;\alpha i_0,\beta j_0}
       =\delta_{i_0j_0}\,W_*H_{\rm Haar}\otimes D_{\alpha\beta}
                          +O_\epsilon(a^{1-\epsilon}) }            \tag{5}
$$
in variation. We use alternating entries of the degree
two form, i.e. the two ordered left derivatives at zero.
Here $\delta_{i_0j_0}$ is the stated color metric.
In particular $D_{\beta\alpha}=-D_{\alpha\beta}$ by
exchanging the ordered sites. The remaining measure
has bound $C_\epsilon a^{-\epsilon}$ by direct counting
in (4) and Variation (2).

**Tree property.** Every vertex on one of the actual paths
is reached by its own path. Indeed read the ternary digits of
the displacement from the lower corner from most significant
to least significant, taking the four ordered coordinate
runs at each place as in Blocking. At a vertex within a
run of place value $3^l$, keep all previous places and
runs at that place. The completed multiple of $3^l$ in
the current run gives the current digit. The remaining
displacement, less than $3^l$, has all its digits in
this one direction. Set all other pending digits to zero.
This is exactly the path to that vertex, including if the
partial run has stopped at a multiple of $3^l$. The same
description applies to a fixed reversed ordering of axes
when used in reading outwards. Thus paths do not rejoin
after splitting. In particular the final two paths are
bond disjoint from each other and from the common prefix.

**Projection.** Retain the same-cell pairs at distance
at most $20D_*$. The proof of §3 bounds all discarded
terms by the error in (5), independently of which witness
records were chosen. Include the cell corners in the
measured vertex set $E$ of Paths. We may discard pairs
within $100D_*$ of $E$ at either endpoint, since their
count is at most $C a^{-1}(1+y)^C$, by the walk length
bound and (3). This costs at most $C_\epsilon a^{3-\epsilon}$.
For the others, if $l_z\ge D_*$, the last $D_*$ steps
give a stretch of §2. The other path uses none of these
bonds by the tree property. The stretch misses the measured
walks, and the angular average of one adjoint entry vanishes.
The same reasoning applies to $l_{z'}\ge D_*$.

In the remaining case the two paths of length less than
$D_*$ in (4) are preceded by a common path of length
greater than $D_*$, since the root belongs to $E$.
Use its last $D_*$ steps in §2. The common adjoint
rotation at both entries has Haar second moment
$$
    \int \operatorname{Ad}(U)_{i_0 i}
           \operatorname{Ad}(U)_{j_0 j}\,dU
                 =\delta_{i_0 j_0}\,\delta_{ij}/3 .                 \tag{6}
$$
This follows by real irreducibility and orthogonality
on dimension three. The same calculation holds with
the remaining fixed prefix factors. It leaves the
matrix in (4) and the original marginal with that
common product forgotten. Every pair with both lengths
less than $D_*$ has distance less than $2D_*$. Thus
we can restore the omitted pairs near $E$ in (4) with
the same cost by Variation (2).

The extra insertion in each term of (4) is now a
gauge singlet after summing its colors. It uses only
two extra microscopic coordinates and transport
within a ball of radius $2D_*$ about one site.
This is smaller than the exclusion radius
$\lfloor a^{-1/100}\rfloor$ in the **original** Graph
argument. Apply Graph §3 to these terms, including the
absolute site cost of (4) in the requested power.
The supplementary transport and the two coordinates
form one extra window, with the coordinates themselves
included in the list of Passage. The endpoint rotations
in Graph apply after the color sums because of the
singlet contraction. This proves (5) on all the original
measured arguments including repetitions and reversals.
It uses no independence of the remaining measure on $A$.

The estimates leave one alternating spin matrix of
measures per cell. They apply to every fixed gauge
derivative by the test bound of Graph §4. They do not
by themselves prove decay of (4) or identify a new
limiting quadratic term.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
