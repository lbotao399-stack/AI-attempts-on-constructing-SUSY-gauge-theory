# Reading the measured variables one assignment at a time

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use [Test](test.md). This note handles
the measured list without transported
even curvature. [Clover](clover.md) adds
that source. For this proof an *assignment*
$\lambda$ includes **all** numerical
choices of the measured fermion expansion
before its summations, including species,
width, root, fine site, branch of a
superposition, polarizations, prescribed
matchings, birth choices and the sites of
the scalar entries. One can further split
the external components and the
permutation signs. Keep each specified
internal contraction, in particular
its singlet color sum and the
endpoint contraction of a mixed
connector. Keep one coincident
site in a scalar entry, not two independent
free positions. A test may depend arbitrarily
on $\lambda$. We do not break an ordered
product of gauge transports into independent
choices of every internal matrix index,
and we do not split the physical product
or a row of that product before taking
the norm.

## 1. Measured incidence prescription

Use the data of
[Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md),
[Widths (1)](../overlap_adjoint_20261205/overlap_division_widths_dec25.md)
and Count of Test. Include both nested
square budgets, all widths to one bond,
ordinary and corrected equation variables,
shared births and noiseless versions,
local columns, the additional four-run
and six-run paths, and optionally
fixed-anchor fermion rays. The choices
below are those of the
[gauge-incidence packet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/README.md)
at the original physical positions of
$L$. Use the measured graph $W$ and the
fixed graph projection $W_0$ there.
Here $G(v)$ means the factor in Test
(1) of one position $v$, over all
the physical labels. Write $G(D)$
for its product on a list of positions.

* Every unpaired direction uses its own
  site factor. On an unpaired extra path
  include its other end and turns too,
  omitting repeated ends of zero runs.
  Treat a local unpaired column as in
  [Sites](sites.md).
* Use actual nested scalar connectors
  and births. For two local columns
  with contraction $c_v$ use
  $\bar c_v+G(v)(c_v-\bar c_v)$ with its
  true mean in the original vacuum.
  For each remaining mixed scalar pair
  without rays, use at its own matching
  site
  $$
               \widehat c_v+
                    G(D)(c_v-\widehat c_v),                       \tag{1}
  $$
  where $\widehat c_v$ is the Table
  connector or zero. Use the ends and
  turns of the extra paths in the pair
  and the site of a local partner in
  $D$. For ordinary fine half pairs use
  these color prescriptions with their
  original spin pairing and their extra
  factor $a$. Keep all scale factors.
* Contracted rays at the same anchor use
  the actual identity. Any other contracted
  ray uses zero comparison and the
  corresponding site and extra-path
  factors above. For every unpaired or
  mismatched ray include the smooth
  factor (1) of
  [Rays](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/rays.md)
  on **every** physical argument. This
  is a tube of fixed physical radius
  for fixed $q$. Its smooth bounds are
  uniform in the number of turns.
* Gauge averages of width at least
  $u=\min\{3^k:3^k\ge y^7\}$ in fine
  bonds are unchanged. At smaller
  widths use the site term
  $m_o+G(o)(Y_o-m_o)$ of
  [Small (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/small.md)
  with its original gauge weight and
  actual unmarked site mean. These
  gauge averages can use bounded Borel
  singlets on their stencils. In the
  estimate the **small gauge averages**
  may have to be summed. Their summation
  indices are not measured fermion
  assignments.

All these prescriptions apply before
the profile differences as in Test §2.
For a branch keeping a comparison and
an actual value with opposite signs
inside one difference, keep its common
factor on **both**. On the nested
fermions with larger gauge widths only,
the entire prescription is the original
unpaired-site rule of Contacts in Test.
At every chosen assignment the physical
coefficient, including its numerical
part, remains linear on the joint input.

## 2. Discrete comparison

Write $U_\lambda$ for the contribution
to Test (2) with its sign and weight.
For the comparison $\mu_\lambda$ set
every unpaired contribution and every
ordinary fine half pair to zero.
Keep the actual mixed comparison
connectors, actual births and all local
contracted means **at the same sites**.
For gauge averages use the small means
and unchanged larger stencils. Take the
joint image on $W$ under product probability
Haar on the fine links, with the original
permutation signs from the grouped order
to the requested order. Write $V_N(L)$ for
the full output variation measure of
$[L]_N$ on $A$ alone, in the same vacuum
units. In formulas $V_N(L)$ denotes the
signed exterior measure, before taking
a norm.

**Theorem.** At fixed $q,t,d$ on the
test balls of Test, with every physical
position at $N$, one has
$$
 \boxed{\displaystyle
       \sum_\lambda
        \big\|U_\lambda-
          \mu_\lambda\otimes V_N(L)\big\|_{\rm TV}
                   \le C_{q,t,d,L,J}e^{-c y^{1/40}} .}            \tag{2}
$$
With no small gauge averages one may use
$C_{q,t,d,L,J} M^{-1/20}$ on the right.
The signs for the output slots in (2)
are those of Test. [Vertices](vertices.md)
bounds the absolute leading sum after
projection, also for arbitrarily many
nested widths. A tensor with an empty
list is interpreted by the same rules.
One may also retain the index of a large
gauge stencil in the sum. The comparison
is to the **actual discrete** unmeasured
coefficient. No rate of approach of
arbitrary moving profiles to their limits
is being used.

Here are details of the proof. They
also specify which estimates of earlier
work can be used inside the sum.

### 2.1. First errors and geometry

For a direct unpaired hit on a physical
letter truncate only for the error, as
in Contacts §2 in Test. Every contributing
microscopic letter then lies in the
zero plateau of that site's factor if
it is hit. This holds also for letters
of a counterterm, and for all needed
profile derivatives and shifts. Outside
the truncation retain the sign and the
full chain tail. For unused-stretch
comparisons use
[Source §2](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md)
as in [Trees §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/trees.md).
The absolute expansion to a fixed power
of $M$ there applies also here. Indeed
there are finitely many physical partitions
and each bare field term in one has
a fixed power bound, by Local (4)–(5)
and Products of Test. For multiple
force and chain windows use precisely
Common §4. A number has no letter or
link to exclude. At fixed assignment
there are still only boundedly many
extra physical stencils or chain
windows to exclude in choosing bonds.
The comparison errors therefore cost
$O(M^{-P})$ for any fixed $P$, even
after summing the absolute weights of
all the assignments and all physical
positions. This order uses
[Passage (1)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md)
with the full retained output.

For each main term keep the exact original
marginal on unreplaced arguments. Perform
the site rotations with the full physical
word restored. All its insertions are
singlets even at a coincidence. There is
no extra pinned site from the physical
positions. Apply the nested forest
reduction of Trees §3, then the additional
path reduction of
[Extra §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/extra.md)
and Rays §2 above. Their inputs to this
reduction are only the following.

1. On a polynomial set of runs and
   fixed microscopic windows a private
   stretch of length $\lceil y^6\rceil$
   can be replaced as above. Repeated
   and inverse traversals use the same
   variable. The principal marginal
   is unchanged on the other data.
2. On a lower ternary forest one can
   eliminate free leaves by rotation
   off the embedded $t$ vertices, keeping
   each fixed-end product. This gives
   the same Haar factor on both sides
   of (2). On the grid of side $u$
   replace long unreserved edges and
   remove short pieces with a free end.
   Reserved pieces and the exceptional
   lower forests are within polynomial
   distance in $y$ of a masked point
   or an active ray. For small gauge
   fluctuations keep also their nearby
   pieces. An active ray uses the
   increasing-turn reduction of Rays
   **before** this polynomial window
   count. The remaining windows along
   it have polynomial count there.
3. All short components still present
   can be treated as windows with their
   outcome partitions by the restricted
   rotations of Frames in Common. The
   joint multiplier is bounded by the
   original matrix bounds. A joint Borel
   test is taken after the common
   composition. Use the rectangle
   approximation of
   [Networks §4](../overlap_adjoint_20261205/overlap_measured_networks_dec27.md)
   for variation.

The hypotheses in this list hold at
the fixed assignments. They do not
use a mutual gap of the physical
roots. The masks in §1 put **all**
remaining windows at a fixed gap from
them. One can cover the support of
the masked test by finitely many enlarged
product boxes respecting these gaps.
For ray tubes use the uniform smooth
bound and omit boxes disjoint from the
support. A fine shift is eventually
smaller than half the gap. Thus after
these reductions [Common (1)](common.md)
applies at each fixed placement.

In this geometry an unpaired local singlet
and a local-local scalar fluctuation
are invariant at their own sites, including
the slot at an unpaired site. Neither fixes
an extra path end. Exclude their stencils
only in the errors for the long replacements
as in Extra §3. Thus the short windows
in the main terms can be specified
independently of the sites of **these**
local observations. In particular the
fixed centers in Sites have the required
polynomial count and do not depend on
those variables. If a local observation
uses an overlapping bond, apply the
long comparison at that assignment
choosing its free portion away from
the bounded stencil. This gives exactly
the same operation on the whole path
product. No global disjointness of the
two paths is required.

### 2.2. Unpaired and mismatched contributions

In any term containing an unpaired
column, count the path sites **before**
the new grid subdivision, as in
[Count §§1–2](../overlap_adjoint_20261205/overlap_local_ward_count_dec28.md)
and [Ray contacts §2](../overlap_adjoint_20261205/overlap_breaking_rays_contacts_dec28.md).
The independent root rotations and the
last-stretch or endpoint tests hold
at fixed sites and with the unchanged
witnesses by §2.1. The restrictions are
made before paying for the unpaired path
sums. Each root class with two or more
weights is summed by the counting square
norms. A singleton uses an already
specified end. Terminal counts, including
cycles, use the full inverse squares in
the site weights. Every output adjoint
has the extra $M^{-5/2+\epsilon}$ by
Common. Thus without rays the path
gain for $m$ such paths and $j$ output
columns is at least
$a^{m/2+(3/2-\epsilon)j}$ up to subpower
losses. This is the absolute count in
Trees (3). With rays use the actual
turn bound in Rays §3. A deletion
retains at least $3/8$ in the power
and a ray cycle of length $b\ge2$
retains at least $(b+1)/4$. The
unpaired local sites contribute
[Count (3) of this packet](count.md)
**inside** the assignment sum. This
step replaces the use of an already
summed local direction in Extra §3.

The scalar sites have polynomial absolute
envelopes by Count §1 of Test and
[Averages §4](../overlap_adjoint_20261205/overlap_reconstruction_averages_dec27.md).
For example, bound transports by their
matrix norms and apply counting
Cauchy–Schwarz at each width pair,
then pay at most the polynomial number
of width choices by the square budgets.
Use fixed gauge sites, with their
absolute weights on the outside, for
this part. This proves $C a^{1/4}$
for all the unpaired errors in (2).
With no unpaired contribution left,
an ordinary fine half pair is paid by
its additional $a$. Also any remaining
term with a centered local-local
contraction has the factor $M^{-2}$
up to subpower losses by Count (3).

For the other terms with a noncomparison
scalar choice apply Rays §3 first to a
mismatched ray pair. The exceptional
fine volume $C(1+y)^C a^{9/4}$ gives
at least the power $9/8$ even against
a nested position. For (1) apply
Extra §4 on the local and additional
grid pairs. The extra-path exceptions
have fine volume $C(1+y)^C a^{1/4}$
and cost at worst the power $1/8$
by the counting square bound. A
local partner of a single path has
site weight at most $C(1+y)^C a^2$
after the opposite half powers cancel.
Its own site is not an endpoint
witness. These are fixed-position
equalities or unused-stretch tests off
the indicated sets, and absolute
counts on the sets. In particular
the comparison term in (1) has the
**same** mask as the actual term in
that difference. No summation over
the positions of a pair is used for
its cancellation. With Common (1)
on the restricted assignments this
part costs at most $C a^{1/10}$.

### 2.3. Remaining scalar comparison

Only the fixed comparison connectors,
births, unmarked means and possible
small gauge fluctuations are left.
For each remaining assignment the total
length of occupied paths, including
the measured grid and all polygon
corrections, is at most $C M(1+y)^C$.
A small gauge site within $C u$ of
this list costs $C M^{-3}(1+y)^C$
by Small (6). Use Common (1) for
its windows. Off these sites make
the Haar replacements on the occupied
products as in Small §3 and restore
all the excluded sites on the comparison
side with the same bound. At this
stage the Haar factor is independent
of the small centers. For each term
with a centered small average use
[Actions (4)](actions.md) on one such
average, then sum the absolute weights
of the others. This treats them
*after* fixing the measured fermion
assignment, and the polynomial total
envelopes of those assignments fit
by decreasing $c$.

When no small fluctuation remains
there is no short window left and
the Haar replacement has error of
arbitrary power at the assignments
of §2.1. The resulting expression is
the discrete comparison itself.
This proves (2), with the claimed
power in the absence of small gauge
averages. The argument has not used
a variation bound on a limit of a
single scalar term of a physical
subtraction.
