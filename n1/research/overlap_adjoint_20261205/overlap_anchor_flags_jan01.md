# Moving a marked root without changing the lattice integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, D08, D12, F05, F06, F09 and the input to E15.2/E16.2.
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input main [c0acad9ce14bbab6b79b84128e6fcccfd19fa138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c0acad9ce14bbab6b79b84128e6fcccfd19fa138).
This is a correction to [Generation §3](overlap_schedule_generation_dec26.md),
[Expansion §§3–4](overlap_schedule_expansion_dec27.md) and
[Energy norm §§2–4](overlap_schedule_expansion_operators_dec27.md).
Use the common-frame correction [§§2–3,6](../actual_raw_repaired_common_frame_audit_20261231/actual-aligned-reference-and-signed-array-correction.md).
Use [the corrected numbered passages](overlap_joint_construction_jan01.md) throughout.
Keep the actual links, masks, witnesses, transport paths, orientation, stationary fit, scalar and original signed normalization.
The operation below is inside a fixed marked density and works on each allowed argument, including zero-density configurations.

## 1. The missing term

In [Startup (1)](overlap_occupied_startup_dec24.md) write $D$ for the actual flags.
A regular term on $X$ has the factor $1_{X\cap D=\varnothing}$.
A selected exceptional entry has support $X$ and a nonempty assigned set $J\subseteq X$.
It tests its assigned flags and requires $X\setminus J$ good.
The selected exceptional supports are disjoint and their assigned sets partition $D$.
[Local §1](overlap_division_local_dec24.md) requires the label sites to belong to the support,
and [Components §1](overlap_occupied_components_dec24.md) requires the anchor there too.

Generation §3 joins the new root $o$ to a support. Expansion after Lemma 2 had instead added it
only to the cover. The second rule leaves the input hypothesis of Local unproved.
Applying the first rule as a literal change of the good test can destroy the coefficient.
Take $X=\{x\}$, $D=\{o\}$, $x\ne o$, a single regular mark $\eta E_X$ and one unmarked
exceptional term $K$ carrying $o$. Take the other factors to be units. On this branch
$$
 [\eta]\,(1+\eta E_X)K=E_XK,\qquad
 [\eta]\,(1+\eta\,1_{(X\cup\{o\})\cap D=\varnothing} E_X)K=0 .
$$
The same example works with a flag halo disjoint from $X$. This tests the algebra of the
proposed operation. No lower bound on the probability of a particular interacting history
is needed. Smallness of a discarded term at $q$ would be inadequate for the **exact**
identity. It would also leave an error before the tuned decay through all the lower levels.

## 2. Exact replacement on a fixed configuration

Use $X^+$ for the support with the required anchor, keeping the original read and its entire
guard. At a simple placement add $o$ to $X$. For a mixed entry
retain all old sites and add the required sites for **each** incident changed occurrence.
Use the original nonnegative placement shares for the norm anchor. For a thin comparison
include the common guarded ball specified in §3 already here, before tuning. Retain the physical expressions in their original
frames. Adding an anchor for the norm does not change a transporter. Pure numbers outside the
arrays stay outside. Leave all unmarked entries unchanged.

1. In the regular exponent use the old formula on the good domain of $X^+$. Retain a second
   copy for the exceptional sum using
   $$
     1_{X\cap D=\varnothing}
       =1_{X^+\cap D=\varnothing}
         +1_{X\cap D=\varnothing}1_{(X^+\setminus X)\cap D\ne\varnothing}.
   $$
   Call this second summand the missing regular term. Expand the exponential of the missing
   terms. All carry a nonempty list of marks. Each unordered surviving selection occurs once,
   since the combined terms are even and a repeated mark vanishes.
2. Take any selection of old exceptional entries, with **old** pairwise disjoint supports, and
   of missing regular terms. Use the enlarged supports for the graph only. Join two vertices
   when these supports meet. Make one new packing entry for every connected selection, using
   the union of enlarged supports and the union of the **old assigned sets**. Require the latter
   union $J$ nonempty. For every missing regular term require
   $$
               X\cap J=\varnothing,\qquad (X^+\setminus X)\cap J\ne\varnothing .
   $$
   Keep the old predicates and tensor order inside the entry. Its exterior good test is on
   the enlarged union minus $J$. It is immaterial how many assigned flags witness the second
   test. It is a Boolean test, without a sum over witnesses. A component with only unmarked
   entries is necessarily one original entry.
3. Sum disjoint packings of the new entries as in Startup. Internally record the constituents
   with their old supports and lists, even if their final supports coincide. For marked
   exceptional entries that were enlarged, only **old** good tests are imposed inside.
   An additional flag in the enlargement is accounted for by the joined component.

**Proof.** In an old packing each flag belongs to one selected exceptional entry. Every flag
in a vertex's enlargement therefore belongs to an entry in that vertex's component. Thus
$D$ restricted to the union is exactly $J$ and every missing regular term has a neighbor
carrying a witness. Distinct components have disjoint enlarged supports. Conversely, split
the new entries into their recorded vertices. Old exceptional supports remain disjoint inside
each component by construction and across components by containment. The open test outside
$J$ and the two tests inside it enforce precisely the old good tests on every regular factor.
Old exceptional supports cannot meet another old assigned set, and their own predicates
were retained. The resulting collection has exactly the recorded connected components.
This is a weight-preserving bijection term by term, also when several factors share a flag
or a new root joins two originally disjoint exceptional entries.

No extra $K$ is multiplied in. For example two missing factors at the same flagged root
produce $E_1 E_2 K$ in combined even notation, with a **single** occurrence of $K$.
If $D$ is empty the second branch is empty. For odd fields carry their individual source
variables throughout and use the signed product of Expansion §3. Different occurrences
at coincident sites remain distinct. All operations are equivariant under the original
reflections and reorderings. In particular no choice of a preferred owner breaks reflection.
This proves equality before ket evaluation, before the signed sum, and without any division.

## 3. Bounds needed for the next step

The following uses the same fixed-order hypotheses as [Fixed marks §§1–3](overlap_order_marks_dec26.md),
[Short (10), (22)](overlap_schedule_short_distance_dec26.md) and
[Columns (2)](overlap_schedule_columns_dec26.md). Large output cover exponents are chosen
before the ratio and the delay, as in those estimates. The argument does not establish their
microscopic hypotheses.

* At the placement level a nonconstant inner term has a descendant in a fixed-radius ball in
  units of $a_q$ about $o$. Its old cover extended to $o$ costs at most a fixed number of
  extra balls. For products of at most $k$ inner factors use the union through $o$, so
  the cost is at most the sum of their covers plus $Ck$. For an intersecting collection
  concatenate the covers along a spanning tree. The resulting exponent costs a fixed
  factor per vertex and the original exponential weights. Changing an anchor at distance
  $d'$ changes a direction or slot moment by at most $(1+d')^P$ by
  $1+d(o,e)\le (1+d')(1+d(o_{\rm old},e))$. Through order $R$ the cost is at most
  $(1+d')^{P(R+1)}$. Here $d'\le C(1+b_q)(1+n)$ for old cover $n$. A spare exponential
  pays the powers of $1+n$, including the count of possible old roots. The remaining
  polynomial in $1+b_q$ is allowed in $P_q^C$ or $\Xi_q^C$.
* A regular input is restricted to a smaller good domain with the same differentiable
  extension. A short scalar still vanishes at identity by monotonicity of cover. In a
  missing term the original support is good, so its value is bounded by the original
  regular norm. New packing entries have a nonempty assigned set. Use the value bound
  of Local §2, with the old predicates and no derivatives of indicators. Each original
  rare event is used at most once.
* For a single merged mark all other vertices are unmarked exceptional entries hitting
  its enlarged support, because mutually disjoint old unmarked supports cannot join to
  each other. Write $B$ for their hit with the required spare cover, as in Fixed marks
  (1). A cover $n$ has at most $(2b_q+1)^4 n$ sites. For a missing term at least one
  hit is mandatory, hence the sum excluding its own cost is at most
  $$
       \sum_{j\ge1}\frac{((2b_q+1)^4 n B)^j}{j!}
       \le (2b_q+1)^4 n B\,e^{(2b_q+1)^4 n B}.
  $$
  The same sum from zero suffices for an old marked exceptional entry. The local hypotheses
  give $B\le C e^{-c S_q^2}$, so the exponential costs at most $e^{n/8}$ after delay.
  For a fixed group before the merger there can be up to $k$ marked factors. Root at
  one, use the same estimate on their union and the product bound on the fixed marked
  factors. If there is no old marked exceptional entry, every new exceptional component
  includes an unmarked one. Consequently the change in the thin flat comparison contains
  either an old exceptional error or the extra $C P_q^C e^{-c S_q^2}$, absorbed in
  Short (22). For the flat comparison take $X^+$ also to contain a common
  ball of radius $C_j b_q$ about $o$ in lattice units, with $C_j$ enlarged by a
  fixed factor. Its cover costs a constant. In the comparison of Short (16)–(17),
  (22), discard from the **comparison only** the old-root and slot displacements
  exceeding a fixed multiple of $b_q$. The weight there includes the projected
  labels. Reserving half its decay bounds this tail by
  $P_q^C e^{-\kappa b_q/2}\le P_q^C t_q$ with the cutoff of Short.
  For retained terms the ball contains both axial systems, the plaquette strips
  straightening one against the other, and the required neighborhoods. On its
  good domain telescope the plaquettes as in Short §4. The number of factors
  and the number of ways to place the fixed derivatives cost powers of $b_q$.
  The zeroth difference costs $t_q$ times such a power, and differentiated
  terms have at least one normalized link derivative with the same small factor.
  This gives $P_q^C t_q$. No frame change across an unchecked plaquette is used.
  Off that domain the missing terms have the exceptional bound above. Thus the
  leading flat regular reading is unchanged.
* For arbitrarily many groups use the **weighted** hits of the individual vertices in
  Fixed marks (1). The hit for a missing regular term is bounded by that of its enlarged
  regular majorant. Count it once more in the positive majorant. The rooted tree estimate,
  with $B$ now including all those hits, costs
  $$
       \sum_{j\ge0}\big(4(2b_q+1)^4 B\big)^j\le 2
       \quad\text{if}\quad 4(2b_q+1)^4 B\le 1/2 .
  $$
  This follows by summing child hits over the parent's sites, using $n^j e^{-n}\le j!$
  for ordered children and at most $4^j$ rooted plane trees. At a merger the marked
  hits have the small radii of Expansion (19) or Energy norm (10), with outer terms
  paid by the incoming separation reserve. A spare cover pays the sum over nearby
  groups, as in Energy norm (9)–(11). Increasing the fixed powers in the radii and
  the delay absorbs the constant per vertex. The cost of adding one ball per incident
  group is exponential in the number of groups with a fixed base, absorbed by
  their spare separation when there is more than one group. A component meeting several groups
  retains all old sites, hence retains the full separation cost up to a fixed change
  of the cover constant. Use the tree sum **at the placement level**, followed by
  the ordinary marked step. It adds no cost on the later isolated linear steps.

## 4. Where to perform the replacement

At Generation §3 apply §2 to all affected terms together, retaining mixed terms.
At Expansion (11) one may first use its algebraic packing identity, still with the
old masks. Then apply §2 before any estimate or lower step requiring the new anchor.
In that first identity, when a clump contains regular factors, their original good
tests against the union of assigned sets must still hold. The clump already includes
the new root. A marked term using only numbers has no support to move.

Apply the identical operation to the subtraction $O(d,\psi)_o$. Its isolated coefficient
is linear in $d$, since a second copy would repeat its mark. For Generation (14) the
coefficient on $I$ with $d_I$ is likewise linear and cannot involve a second mark in
$I$. The other terms there use only proper subsets. Thus the triangular solution for
$d_I$ and the isolated equation for $d$ in Expansion (14) apply to the corrected arrays,
with the same free leading terms. Recompute the auxiliary numbers after this operation.
In particular a singleton in Generation (14) carries the **net** emitted number including
the old Products subtraction. One cannot infer that this number is zero after a change of
placement. The old and new lower-scale emissions each have bound
$C P_q^C\sum_{s<q} M_{s,q}^{-29/10}\le C'P_q^C$ by Short Lemma 1(c) and the linear
total-root estimate. The higher common emissions cancel in this difference.
An auxiliary singleton number only changes terms of lower degree in Generation §8.
It is removed by centering in Expansion (20), and it does not alter the physical
singletons or their normalization.

For [Functional §5](../mass_gap_20261227/gap_periodic_functional_dec27.md) perform the same
operation on the A and P readings using the **A** subtraction in both. On a common lifted
read the two incidence rules and assigned-set tests agree identically. In a product
difference telescope one changed factor at a time. With the distinguished hit of that
section the tree sum for this choice is bounded by
$\sum_{j\ge0}(j+1)2^{-j}=4$, after taking the same spare cover. A difference in a winding
read is kept in the long-support error there. Thus its $C\Xi_q^C e^{-c'u_q}$ bound
persists, including the scalar comparison. There is no independently retuned P source.

The [finite check](check_joint_anchor_flags_jan01.py) exercises the packing identity.
Analytic estimates use the preceding bounds and their stated inputs. No assumption about
a positive energy threshold enters.
