# Original blocked gluinos and equations beside separated microscopic currents

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§116.5 and 118, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955. Keep the actual order
and sampling of the following adjoint estimates and
their stated hypotheses.

* [Paired (1)–(5)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Paths (1)–(4)](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Passage (1)–(7)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Auxiliary (1)](overlap_microscopic_marks_auxiliary_dec26.md)
  **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**.
* [Variation (1), (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Family (1)](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Insertions (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Saturation §1](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Products §§2–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Translations §§1–2](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Line §§1–3](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Joint §§1–3](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–3](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Marked (2), (5)–(9)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.

## 1. Estimate with the original, unreplaced paths

Use the four-axis antiperiodic massless adjoint Majorana
overlap theory of Joint with periodic SU(2) links,
trivial center background, all occupied components
and the common vacuum $\mathcal Z$. Fix the physical
period $d$ and use $a=a_N$ for the microscopic
spacing. Include the gauge graph $W$ of Graph with
the full grid there, the prescribed fixed polygons
and all common subdivisions. Let $A$ denote the
history from fixed level $s$ through zero, with all
the output slots at $s$.

Take a fixed list of pairwise separated clover currents
of Paired §1. In particular a **single** current can
have any allowed profile. Use the original microscopic
birth. There is no separation between a current and
an elementary row or between elementary rows. Use any
fixed finite list of the **actual nested** ternary grids
of positive widths $u=3^j/32\le d/32$ in Joint §1.
Keep all their coordinates in Family (1), including
the equations with the combined equation subtraction,
noisy gluinos and ordinary means without noise. Keep
all raw auxiliary contacts, including those with the
currents. We also allow the centered choices below.

Write $\nu$ for the joint coefficient measure on
$(W,A)$, with division by $\mathcal Z$. Use the
left sources of Contacts in their physical units and
the current marks of Marked. Keep their actual order.
Let $\nu_{s,N}$ be the coefficient measure on $A$
with the same currents alone, using centered auxiliary
slots as in Graph §1. Use $\widehat Z$ of Sewing
for the indicated elementary rows with these widths,
and $H$ for product probability Haar on the microscopic
fundamental links. For every fixed coefficient we have
$$
 \boxed{\displaystyle
      \left\|\nu-W_*(\widehat Z\,dH)\otimes\nu_{s,N}
                         \right\|_{\rm TV}\le C a^{1/4}.}          \tag{1}
$$
The bound uses the coefficient Hilbert norm before
application of a bounded output test. It includes
the constants of Paired and the fixed geometry and
units. The estimate is a comparison with the actual
centered marginal at the same cutoff, with the
elementary polynomial in its own variables. Where
the two coefficient lists are interleaved use the
permutation sign to their given order.

For the normalized current components of Line
in the physical prescription, the right hand
product of measures has the limit of Joint on
the fixed graph. In fact Products §4 and
Translations §2 make every multiple-label
initial term zero for disjoint supports, including
the scalar corrections. At a singleton current
there is no scalar. Thus these are the actual
renormalized products, and the estimates of
Graph and Auxiliary apply to this marginal.
For the unmodified bare clover row with a
depth-dependent physical vector we use (1)
without assuming a limit of that vector.

## 2. Finite source calculation

At a fixed set of original links and shared
draws, let $\theta$ be the sum of the current
rows $u_i$ with their odd source coefficients
as in Marked §3. Write $\xi,\eta,\zeta$ for the
equation, ordinary and auxiliary sources.
In Contacts (1) the equation rows before the
overlap $D$ are $F$ and the ordinary fine rows
are $\sqrt a\,V$. Keep the auxiliary column
$B_s$ of Variation, with all wave factors.
Set
$$
       r=\sqrt a\,V^T\eta,\qquad z=B_s^T\zeta .
$$
Use $C$ for the charge matrix and $N$ in the
next display only for the shared birth matrix
of Contacts. The elementary factor and the
whole current polynomial with raw auxiliary
slots are
$$
 \begin{aligned}
  \widehat Z&=\exp\!\left(\xi^T F C^{-1}r+\eta^T N\eta/2\right),\\
  \widetilde{\mathcal Y}
    &=\widehat Z\,
       \exp\!\left\{
          \xi^T F C^{-1}(\theta+z)
          +\theta^T C^{-1}(r+z)
          +r^T C^{-1}z
          +r^T C^{-1}r/2+z^T C^{-1}z/2
            \right\}
           \Phi(\Psi;\theta+r+z).
 \end{aligned}                                                      \tag{2}
$$
Here $\Phi$ and $\Psi$ are the centered
coefficient map and occupied state of Words.
First remove the combined equation square by
$\exp(-\xi^T F D C^{-1}F^T\xi/2)$.
Then use Insertions (2) with the three
ordinary source contributions on the same
slots. Remove just the current self form
$\theta^TC^{-1}\theta/2$, which vanishes
anyway on this list by separation and
the square of an odd mark. In each mixed
form the factor $1/2$ cancels because the
odd interchange and skew transpose agree.
This proves (2), including terms at zero
vacuum Pfaffian. The top factor of Saturation
uses $\theta+r+z$ on its kernel lines.
No equation or block noise supplies any of
those lines. Passage to field order uses
$(-1)^{k(k-1)/2}$ for the entire ordered
coefficient with $k$ odd labels.

For an auxiliary list that is partly centered
use the two species in Auxiliary §4. With
$z=z_{\rm r}+z_{\rm c}$, delete the pure
$z_{\rm c}$ half form, keep the cross term
$z_{\rm c}^T C^{-1}z_{\rm r}$ and remove
the centered incidences as prescribed.
Keep actual equation contacts or subtract
the designated rows as in Contacts §3.
The estimates below allow every such deletion.
No claim of cancellation between two different
incident terms will be needed.

## 3. Terms with a free endpoint

For a cell of side $b=u/a$ the ordinary row
before $\sqrt a$ has site matrix $a^2$ times
its signed adjoint transport and spin entry.
The equation before $D$ has $a^{3/2}$ at a
site, as in Paths §3. On an intersection of
two cells of the given grids either the cells
agree or the smaller one lies inside the larger,
including at the lattice boundaries with the
half-open convention. On every site of this
intersection the common descent in the smaller
cell cancels in the charge pairing. The remaining
connector between the two corners is the
actual product on the smaller grid by Blocking
§3, including its spin signs. It uses $W$ only,
since for large $N$ all fixed widths are multiples
of the moving grid width. For side $b'$ on the
second cell the three elementary pairings in
(2) use this common connector and spin pairing,
with coefficients respectively
$$
 \begin{array}{c|c}
  \text{pair}&\text{coefficient on a nonempty intersection}\\\hline
   \text{equation and ordinary}& a^4\min(b,b')^4\\
   \text{two noisy rows, births only}&
                a^4\min(b,b')^4\,a(\min(b,b')-1)/2\\
   \text{two ordinary rows, fine contact}&
                a^4\min(b,b')^4\,a .
 \end{array}                                                       \tag{3}
$$
These formulas follow by summing the site entries
and using the actual common births in Contacts (1).
Different ordinary sources may have zero noise.
The mixed entry and the birth entry therefore
give precisely $\widehat Z$. Their bounds
are constant. The last line costs $C a$.
This reduction is an identity on links and
does not release any of the links of $W$.

Expand the remaining coefficient of (2).
A current not in the occupied factor has
one incidence only. Call an endpoint free
if its site sum in an elementary path is
still to be performed after (3). The full
list of such endpoints is as follows. The
right column is the exponent of $a$ available
per site, allowing a loss $a^{-\epsilon}$
for every fixed $\epsilon>0$.
$$
 \begin{array}{l|c}
 \text{occurrence}&\alpha_i\\\hline
   r\text{ in }\Phi & 5/2\\
   \theta^TC^{-1}r & 3\\
   r^TC^{-1}z & 5\\
   \xi^T F C^{-1}z & 4\\
   \xi^T F C^{-1}\theta & 2 .
 \end{array}                                                       \tag{4}
$$
Indeed each $u_i$ in a contact costs
$C_\epsilon a^{1/2-\epsilon}$ at its
site by Paired §1 and compactness of
the clover. Each entry of $B_s$ at that
site costs $C_{\epsilon,s}a^{5/2-\epsilon}$
by Variation (7). Also $z^TC^{-1}z/2$
costs $C_{\epsilon,s,d}a^{1-\epsilon}$
in coefficient norm by the matrix bound
there, since the output dimension is fixed.
The same holds for the two species and
their cross term. Only the last row of
(4) is distinguished in Paths (1).
Its different occurrences involve
**different** currents. They satisfy
the separation condition of that lemma.

Fix the sites of (4) and resolve their
finite spin and color indices. The first
line uses one unscaled centered coordinate
in $T_{I,s}$ for each such site. All currents
still in $\Phi$ are summed rows in that ket,
and all current incidences with $z$ have
the factors $e_i$ of Paired. The alternating
output products are bounded by the absolute
component sum on a finite-dimensional space,
with the stated reordering signs. Use Paired
(1) on just these currents and fixed slots.
The bounds on the remaining coefficients
in (3)–(4) are pointwise. This proves
property 1 of Paths §3, using arbitrarily
small losses on the finitely many factors.
In particular there is no absolute site sum
of an untouched current here.

For property 2, use the expansion of Graph
§2, allowing the extra fixed microscopic slots
and the finite list of resolved endpoints.
One can check it here directly. Expand each
remaining current over at most $(d/a)^4$
microscopic sites. Its gauge dependence
uses the original clover. Each output
pairing uses a single additional site sum.
Each entry of $B_s$ at fixed first output
and later choices depends only on the actual
first window about its microscopic endpoint,
by Variation §5. All these windows have
radii below $\lfloor a^{-1/100}\rfloor$
eventually, and the count of windows and
unscaled slots is fixed independently of
depth. Their absolute cost is at most a
fixed power of $1/a$, also after removing
the powers in (4). The additional kernels
below $s$ are the unchanged probability
kernels. Every free path occurs linearly
in adjoint entries. The other elementary
products have already been assigned to
the walks of $W$ by (3). This proves
property 2. In using Passage (1) the
selected bonds need not be the same on
different terms of this expansion.

If at least one endpoint is free, Paths (4)
gives the right side of (1) on these terms.
In particular an equation with a current
has not been dropped by treating the latter
as a centered slot independent of the equation.
The estimate handles this contact in the
signed measure **after** projection onto
the stated arguments.

## 4. Remaining terms and the common limit

Suppose there is no free endpoint. A current
incidence with $z$ gains $a^{1-\epsilon}$
in Paired (1). A fine ordinary or auxiliary
self contact gains at least $a^{1-\epsilon}$
by (3) and the estimate following (4).
All other current and fixed-slot costs in
Paired use at most $C_\epsilon a^{-\epsilon}$.
This proves (1) on the terms containing at
least one such incidence. There remain
exactly the factors
$$
             \widehat Z\,\Phi(\Psi;\theta+B_s^T\zeta)
$$
with the specified coefficients of the
currents. Use Graph (1) with power one,
multiplying by $\widehat Z$ only on $W$.
For the more general clover weights of
Paired §1 one uses the proof of Graph:
its expansion (2) is the one just verified
and the current rows are gauge singlets.
The argument by endpoint rotations
therefore applies after summing the
terms with their own exclusions. This
gives the remaining term in (1).

Use fixed-level substitutions on the same
history for observations at several lower
levels, on both ends of every relevant
contact. The bounds in Variation (7)
and the fixed field units give only
constant factors. For the two species
of auxiliary sources, the leading output
uses their sum in the occupied factor.
Thus (1) compares several raw and centered
observations simultaneously, also if they
read the very same row.

For the normalized physical labels project to
any fixed measured graph of these widths and
the prescribed polygons. The right side in
(1) uses exactly the measured coefficient of
Sewing (2) in this case, with the microscopic
physical marginal. Its comparison to the
retained insertion at the choice of Joint
§2 tends to zero. Equation (1) proves equality
of their limits in variation on the fixed
arguments, including bounded Borel rows
depending jointly on those arguments.
For local data Volume then gives the
same four-space coefficients. The order
is the fixed-period cutoff limit first.
There is no claim of a rate for either
physical limit or for the choice of
retained start. Bare clover rows with
unspecified limiting vectors have only
the same-cutoff estimate of §1.

At one width and with just the original noisy
field $\chi_b$ in its own dimensionless units
as in Marked §1, divide the two legs of the
birth entry by $u^{5/2}$ each. At equal
corners this gives $(1-1/b)C^{-1}/2$ in
the source polynomial and zero between
different cells. The additional fine
contact is $C^{-1}/b$, in agreement with
the order in (2). The leading term loses
the fine contact in the limit. The stronger
bounds on the single-current response
require keeping track of each degree
of the remaining path terms.

This argument uses pairwise separation
only for different current marks.
For colliding currents neither the
four-row scalar in Paired §4 nor a cycle
of two distinguished endpoints is covered
by this proof.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
