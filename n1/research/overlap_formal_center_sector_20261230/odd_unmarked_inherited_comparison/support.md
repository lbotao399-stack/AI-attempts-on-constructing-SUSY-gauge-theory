# A closed diameter test for inherited terms

Use [the conventions](README.md), $n=n_s$, fine side $Ln$,
$r=n/32\in\mathbb N$. All diameters use the periodic maximum
metric. Call a support **small** if its diameter is strictly
less than $r$ on the corresponding side. A **short** A label
instead has cover count $<m_L=\lceil L^{1/3}\rceil$. Small
supports may have very large cover count. Apply the small
test to the complete stored support, irrespective of the
number of surviving slots.

## 1. No return through blocking

For centered parent $\pi(x)=\lfloor(x+(L-1)/2)/L\rfloor$
in each coordinate, write $x=L\pi(x)+u$, $|u|\le(L-1)/2$.
For any pair of representatives, choose the deck shift giving
the shortest parent difference in that coordinate. Use the
**same integer shift** at period $Ln$ for the original pair.
Thus for every old support $X$ and every current record $Y$
containing $\pi X$,
$$
 d_f(X)\le L d(Y)+L-1,\qquad
 d(Y)<r\ \Longrightarrow\ d_f(X)\le Lr-1.                         \tag{1}
$$
The implication applies to the **union** of all children.
It is exact even if $d(Y)=r-1$, with equality possible by
opposite cell offsets. In particular a difference born at
$d_f\ge Lr$ can never feed a small record through blocking,
union, attached tests or signed coordinate isometries.
This gives a support property at arbitrary depth, without
estimating a product of response constants. See
[Geometry](Geometry.lean), especially `allChildren` and
`neverShort`.

Take the complete support convention of N pp. 44, 133–134,
145–148 and 160, A/integrand 214–276 and A/lifts 27–60,
163–185. A last external flag predicate alone has a fixed
incident-face fringe outside the overlap relation. A lift
includes this fringe. At the next integration it is an
actual argument and included in full. Equation (1) needs
only its **center** at the older scale. The rough estimate $L(d+2)$ would not close this
same relative cutoff. There is no loss of one new
fringe in the threshold at each step.

For the lift pick a point of $Y$ and nearest copies of its
other sites relative to that point. Pairwise differences
in this box are strictly below half-period, so in fact all
coordinate spans are $<r$. Lift every fine site using its
own offset in the indicated lifted cell. The spans are
$<Lr$ by (1). The fixed final fringes, small group boxes
and slack for ordinary stencils fit inside the injective
margin. Every recorded walk lifts there, including crossed
seams. A winding excursion cannot be in this case, even
if the two endpoints agree physically. The same small chart
contains any original support that entered the computation.

## 2. Exact meaning of agreement

Take common geometry, labels and complete tensors as in
A/lifts. Pull back each small A coefficient from the ordinary
four-AP chart to the actual odd argument by the following
rules. Write $b=T+T^t$ for the alternating period matrix over
the binary field with $T$ strictly upper triangular. In the
shifted representative of Odd/charts use
$$
 q_n(v)=\left\lfloor\frac{v+(n/n_0-1)/2}{n}\right\rfloor,\quad
 \widehat U_{vw}=(-1)^{q_n(v)^t T(q_n(w)-q_n(v))}U_{[v][w]},\quad
 H_a(v)=(-1)^{a^tTq_n(v)} .                                       \tag{2}
$$
Use this also on the fine lattice. The identity
$q_{Ln}=q_n\circ\pi$ follows by division with remainder.
Consequently the signs are one inside a cell and match the
coarse sign on a crossing. The fine slice is root-fixed.
Changing the lift by $na$ multiplies the fundamental links
by the two endpoint signs $H_a$. The adjoint coordinates
are unchanged. The four AP spin frames on **both** sides
are pulled along each path, including paths in canonical
reductions. Internal factors cancel in pairs. At the
external sites the relative signs are diagonal. Retain
all physical positions. A center change alone compares no
two inequivalent period classes.

For a small hard group use its one chosen lift from Odd/charts
150–205. If $v$ has copy $\widehat v=v+na_v$ in it and the
record translates that group by $nc$, use the A frame
$g_vH_{a_v}(v)^{-1}H_c(\widehat v)^{-1}$. The framed inputs
to the ordered net then agree. A further shift $d$ changes
the composed rule from the one with relative shift $c+d$
by the **constant on the group** $(-1)^{d^tTc}$. It
cancels on the framed bonds and on undoing the fit.
Use displacement relative to the group for every reader.
The single total shift $a_v+c$ from the period representative
would allow a site-dependent error. On a small record all
the active boxes of a queried group fit the group test.
For a nonsmall record retain the actual Odd rule, including
the sign-normalized tree for a group failing its chart test.

Here is why this convention works under inheritance.

* At startup every assigned flag has its original halo. A
  new flagged output contains its whole seed product and
  $500b_s$ halos. Exclusions and subsequent changes of
  masks only merge these supports. Take $4R$ for the fixed
  hard-group neighbor radius of Winding/repair, much smaller
  than the assignment halos by delay. Nearby assigned hard
  sites must belong to the **same** packed entry. Consequently
  the group determined using that entry's assignment is the
  one used by all its readers. Its determination uses only
  the original incident-face tests and suppression windows.
* In a separated term use only selected fine assignments.
  Require every assigned site to meet a retained nondefault
  face. Test hard fine faces only with all vertices in that
  assignment, with the complete negatives and the near-seed
  fine partitions, including eligibility and suppression
  queries. These give the original answer in the compulsory
  halo on any nonzero branch, also for a noise-only seed.
  Use actual output seeds at coarse arguments. A reader
  of shared group data joins its owner before evaluation.
  A new reader or another nearby assignment changing a
  decision already intersects the retained tests. A hard
  group is paid once. Never recreate a distant unselected
  fine flag on a separated evaluation.
* At the slice the fine frame change uses the inverse
  gauge simultaneously with the links. Conditional Haar
  translation by the ordered signs is once per active site,
  preserving that change. The frame signs depend only on
  geometry and the fixed hard decisions. Winding/repair
  136–240 supplies the halo and frozen-coordinate rules.
  Inactive frame values are unused. These properties hold
  on the stable lists under zero padding. They would not
  follow for arbitrary bounded functions of dormant tags.

Thus the short-diameter pullback $T_s'$ is a contraction in
the stated array norms. At the same stored support the slot
changes are signs in the physical basis. Link directions
commute with center multiplication, tag suprema can only
decrease, and an allowed local germ is read on the same
tested domain. If a full ordinary field is desired, complete
the unused links arbitrarily. No global small-field test
is imposed on that completion. This is where locality of
the **coefficient** domain, including all consulted tests,
is used. This norm assertion does not rely on invariance
of a coordinate absolute sum under arbitrary orthogonal
color rotations.

## 3. Inherited occupied charge and ordering

Assume the small entries of the two input lists agree as
above. Do not assume any equality on their complements.
At a fixed output use the original A/integrand (1) at
the fitted wave and the full displaced references. The
ordered input is the regular exterior exponential times
the disjoint exceptional polynomial, to the left of the
successive comparisons. Ordered Wick evaluation acts on
the whole word before any scalar factorization.

The reference at each resolution has relative rank two
modulo four on the admitted odd arguments by A09, F/anchors
and the same-lattice continuation in Odd/charts 233–263.
On an intact hybrid every face is from one endpoint by the
region rule. Hence neighboring reference **differences**
are zero modulo four. Apply the four-character projection
to a whole change in A/rotation (2) on the intact identity.
It keeps all neutral increments modulo four, including
every word reaching the required rank. Wrong-degree
sectors sum to zero on the intact identity. The
off-sector list is its bounded ordered expansion with
that filter retained. It asserts no projection or rank for
an off-sector kernel.

In a word let $c$ be the number of creations minus removals.
Each regular or exceptional inherited monomial has $c=0$
modulo four. This holds at startup. A change can contain
many generators. For instance two changes of letter number
$+2$ **inside one change product** can give $+4$, so
filtering every quadratic separately would give a different
list. Reordering a comparison word at one coordinate and
its centered contact expansion preserve $c$ on each nonzero
piece. Contractions remove opposite types. The signs are
the original permutation signs, with the half correction
only in the reduced comparison symbols. This is separate
from centering a comparison generator by subtracting half
its trace. Cross-list contractions use the ordered $M,1-M$
rule with incoming projections. The two occupied
lists use physical signed keys, site, spin, color and list,
with a unique accepting occurrence. Repeated signed incoming
slots give zero. Repeated comparison coordinates join
before deletion. Whole-site eligibility and path choices
precede this counting convention.

All operations preserve charge zero modulo four for the
increments, hence even parity. For a rectangular transfer
with occupied fine rank $u$, plus dimensions $f,g_+$ at
fine and coarse levels and output degree $v$, the degree
equation $v+f=u+c+g_+$ gives $v-g_+\equiv2$ in the odd
case. The paired scalar and graph are those of the
compatible wedge. This statement uses no nonzero vacuum
pairing. The filter, reductions and balance implication are
proved in [Charge](Charge.lean). On the A side the baseline
charge is different but the increment rule is identical.
This is essential to matching the local lists.

## 4. Locality of the raw coefficient

Go through the two expansions before any local regrouping.

1. Each occurrence keeps its entire projection, eligibility,
   profile and companion data, sign path, anchor and tested
   support, including all coordinate deletions, sends and
   acceptances. This applies to a repeated regular label with
   its exponential divisor and to a selected exceptional
   label with its assignments. The latter can meet several
   compulsory products. Retain all negative queries. Neither
   an absence decision nor projection onto a scalar deletes
   its read support.
2. On the common lift use the original window inverse and
   affine rows. Their selected entries and all crossing
   terms agree, including holes, by (2) and root-fixed
   gauge covariance. Every ordered inverse discrepancy
   chain and ratio keeps the complete sequence of windows.
   A full inverse need not have finite range. The joint
   marginal of the distinct arguments has the same covariance
   and mean, and uses the same held subset and Jacobian.
   All physical copies share one tag, Gaussian argument
   or frozen Haar value. Use the restrictions of the actual
   instruction law on the same torus.
3. The raw-tree compatible column and the independent
   repair use their respective lifted arguments. Keep
   the full ordered comparison simplexes and the original
   bounded extensions after deleting a test. Each path
   factor transports between the indicated lifts, the
   grouped square errors use equal lifted endpoints, and
   centered diagonal terms keep their paths. Every such
   operation on a small support therefore gives the same
   tensor, with both column multipliers continued in the
   same wave. There is no inverse of the physical plus map.
4. A selected contribution to a small component sees only
   small children by (1). Every counterpart exists in the
   padded list in both directions, including on zero
   branches. Separated components factor by disjoint read
   lists and block covariance. The local tests recover
   precisely the same allowed assemblies by N pp. 147–148.
   Keep the common ket once outside these operations.

It follows that **any** fixed joint small coefficient agrees,
including a cluster with arbitrarily many letters, contractions
or old supports. For a finite list this is just congruence of
local operations applied to the same tuple. The finite
support argument is `form_eq`, `compare` in
[Splice](Splice.lean). The integration claim uses the actual
change of variables above. The passage to infinite lists
uses [the absolute estimates](bounds.md). This proof gives
pointwise equality on the prescribed branches and their
smooth extensions. Use the same deterministic threshold and
tie conventions everywhere the supremum runs. Neglect
integrated null sets only for fixed external data. At
bare startup use the open good branches of A/startup
27–31 and pad excluded equality branches identically.
The bare chord equalities are Haar null and the bare
fine links are integrated.
