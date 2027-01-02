# Selected physical Wick assignment: exact component restriction, reconstruction and graded sign

Li Botao, project owner; OpenAI Codex, independent U1/formal lane,
2 January 2027 UTC. This is the selected physical assignment source
needed by the current actual U03/U04 global pregraph-to-local component
packing. It neither asserts that the full physical covariance is block
diagonal nor assumes a new independent gauge law. The preliminary
native source statements below are derived directly from the original
finite objects; this note is a mathematical proof, not itself a
complete Lean replay of the missing current native dependency tree.
The old basis and comparison half-CAR factorization are separate
suppliers in the construction lane. No score change.

## 1. Exact source pins and actual selected component class

Use main 45ce40323324dbb3897467e97e394b13cbe824d3, the following
original source blobs (filenames are unique within the indicated
original packets):

* u04_actual_wick_owner_source_delta432_20261230:
  OriginalActualWickOrderedRecords851.lean
  e9d20db98ae41573bad4d99db898122f2754722f;
  OriginalActualWickRecordCoverage851.lean
  d627f83e4e5eb0835bb93a8528c1b3ff029f91e5.
* u04_actual_generated_finite_wick_base_owner432_20261230:
  OriginalActualWickGeneratedBase851.lean
  c0280205710d20728ac4ef9e2c8b2849c8234cf3;
  OriginalActualWickRecordDecoration851.lean
  152634061e0a441a3103b6f2fed7adfac97c2cb5;
  OriginalActualWickUniqueness851.lean
  8e71329bad7f5b2aac8862a9609155d5436314ea.
* u04_actual_generated_component_path_rows432_20261230:
  OriginalActualWickSeparateComponent851.lean
  bfcf595ae8ad45340260a232e0b66fe061fc472a;
  OriginalActualWickCrossComponentSwap851.lean
  3cdd28082174eb86546da52d60794e6582a79523.
* dot_native_corrected_ordinary_transfer_and_old_read_sources_20270101/B1:
  ActualOldPhysicalTwoListOwnerDecoration432.lean
  9be560f6034427272376efa95d2a3dde75c3fe9e.
* dot_actual_old_final_merged_K_and_chronological_source_20261231:
  ActualOldLaterInheritedMarkAssignedStep432.lean
  02aa344f5efde7c436585e8e67535008fd7067a4.
* dot_actual_old_later_inherited_assignment_locality_sources_20261231:
  ActualOldPhysicalAssignmentRelabelVectorEq432.lean
  5db7f87e1ff32f942ca8482280a534f802b970cf.

The literal inherited key of the current direct U03 step is

    key = actualOldLaterInheritedThreeListKey432 A C
        : Fin n ↪ ActualSlots (Slot N.val),

formed from actualOldThreeListWord [] (A.sort (·≤·)) (C.sort (·≤·)).
The old versus comparison tags in ActualSlots remain distinct even for
coincident underlying physical slot or site. In the current inherited
step the first raw list R is empty. We retain the general R,A,C
shuffle formula below for later startup/marked applications, when a
genuine complete raw owner assignment has also been supplied. A
numbered position i:Fin n is never identified with its site.

Fix the single physical held chart, the actual positive open/pair
path matrices O,Cmat from actualOldResolvedOpen/Pair W, the genuine
numbered old and comparison basis selections A,C, and the current
complete original prior/region/guard/graph/contour labels. Let

    d : ActualOldLaterInheritedWickAssignment432 W A C
      = ActualPhysicalAssignment key O Cmat.

At a numbered position i, this is precisely one of:
* open: the chosen actual output target o and complete physical path
  p : O.Path (key i) o, with its original coefficient/read list;
* send: the chosen literal later acceptor j:Fin n and complete path
  p : Cmat.Path (key i) (key j), with its original coefficient/read list;
* accept: the actual unique Unit marker.

Only a d satisfying generatedMatch for an actual ordered Wick record
has a nonzero *matching* contribution (actualRecordPathMismatchZero).
This is geometric matching of numbered occurrences, not numerical
coefficient nonvanishing.

An owner is furnished for each of the inherited/region letters by
actualOldLaterPhysicalKeyOwner432 and its old/comparison membership
theorems. The actual old and comparison sets are included in their
genuine original provenance/word carriers. In the inherited key there
is no raw owner-none case. There is no claim about an unprovided raw
owner in a different startup key. For each actual selected send i→j,
the theorem actualOldSelectedSendOwnerTargetRead432 gives its literal
target-site token in BOTH owner decoration read lists, using the
original nonempty slot-read token. This remains true for zero-length
or identity path terms. Hence the global selected graph whose edges
record true owner support intersections joins their components. If
they already have the same owner, the conclusion is immediate.

Write g(i) for the actual resulting component of the owner of i, on
the fixed global component class, with any fixed deterministic total
order of components. Then

    d sends i→j  implies  g(i)=g(j).                         (1)

Equation (1) is a property of this selected graph-supported
assignment, not a statement that the full covariance Cmat across
different components vanishes. The selected A,C are surviving
basis letters, not the entire raw source before comparison/old
exterior reduction. Deleted letters are absent from this particular
Wick word but their original full raw/guard/region/prior read tokens
remain in the owner support and complete selected graph signature.
In particular hC:C⊆word.value.raw.toFinset is an inclusion, not
permission to reconstruct a graph from C alone. The already fixed
complete selected graph, guard, scalar and old coefficient decorations
remain global; we do not generate, delete or reprice them here.

## 2. Exact dependent restriction and inverse

For a component c, define the fiber F_c={i∈Fin n : g(i)=c}.
Enumerate it in increasing original numbered order with the unique
order-preserving embedding e_c:Fin n_c ↪ Fin n, n_c=#F_c.
The local key is k_c=key∘e_c. In the original inherited convention
this is exactly the local actualOldThreeListKey on the old/comparison
basis subsets A_c,C_c, because filtering a strictly sorted list
retains the same order and the three-list concatenation preserves
its original list tag. Filtering R,A,C separately is the general
version. In particular there is no additional coercion of an old
letter into a comparison letter or a color trace. Keep the complete
physical signed slot and list key on each occurrence.

The local assignment d_c at u:Fin n_c is defined by the following
three mutually exclusive actual cases for i=e_c u:

* For open (o,p): retain exactly (o,p) under k_c u=key i.
* For send (j,p): (1) implies that the unique local numbered
  v=e_c^{-1}(j) exists. Retain (v,p); the dependent path endpoint is
  k_c v=key j, so p is the very same physical Path occurrence.
* For accept: retain the Unit marker.

The equalities of path types are literal equality substitution from
the same physical key, not a bijection of independently chosen path
matrices. This is the same dependent-slot transport principle as
actualPhysicalAssignedSlotTransport432, now with the original index
embedding and unchanged physical matrix in place of a new same-shape
matrix. The ordered local slot-read list and actual path coefficients
are its original global ones, not arbitrary numerical replacements.

Conversely, given exactly these local assignments on the actual
fibers, a global index i has one c and unique u=e_c^{-1} i. Map an
open and accept back identically and a send (v,p) back to (e_c v,p).
The two maps are inverse case by case because e_c is injective and
has image exactly F_c. Thus the set of actual global assignments
with internal sends relative to this fixed partition is exactly
the dependent product of the local assignments with local targets.
No combinatorial multiplicity, no representative choice, no sum
over competing colors. Every physical Path label is retained even
if its numerical value equals another path.

This is a bijection on the INTERNAL-SEND predicate. For a finer
global component signature specified by actual graph read supports,
a global choice in that signature restricts to a family of local
choices satisfying the corresponding joint signature condition.
The inverse reconstructs the unique global d and the exact
complete graph/read condition can be tested on it. If the full
support signature has been fixed separately for every owner and the
component supports are disjoint, compatible local choices preserve
that class. If only the partition or local individual admissibility
was fixed, recombining local choices can create cross-component
support intersections; retain the joint compatibility condition
for exact signed sums. For a POSITIVE absolute majorant one may
enlarge by dropping that condition. This is not exact independent
factorization of the selected signed sum.

The sender's target token is copied into its local owner read
support to prove the graph intersection; its acceptor already owns
that token. The original actualPhysicalAssignmentReads432 contains
the acceptor's query; the decoration theorem proves the added
sender occurrence has a globally existing read. Thus one must not
charge a second arbitrary numerical coefficient, new Gaussian
moment or new query probability merely for that graph-decoration
copy. The positive physical weight of one d factors across slots:
one original open coefficient, one send coefficient with the
original h^-2 convention, one accept unit, no extra factor from
the duplicated support token. Grouping these finite factors by
their true owner components is exact.

## 3. Ordered record restriction is a unique actual generated match

The actual original WickRecord is (opens,pairs,sign); the recursion
actualWickRecords processes the suffix of the numbered ordered list
first. At each first letter i it either puts i at the beginning of
the opens, or contracts it with one currently open later letter j
of the suffix, removes j from the opens, and prepends (i,j) to the
pair list. firstContractRecords multiplies the sign by −1 once
for every earlier surviving open in that suffix before j. Thus
the actual records have stable increasing opens and increasing
first endpoints of forward oriented pairs. The original
actualWickRecordSlots gives occurrence permutation; forward-pair
and no-duplicate results give disjoint distinct endpoints;
actualWickDecorationInjective gives uniqueness including sign.

For completeness the recursive record roster on a strictly ordered
numbered list contains EXACTLY one record for every partial matching
(disjoint unordered pairs, each oriented earlier→later). Here is
a direct proof including existence: if first letter i is unpaired,
take the record of the suffix matching by induction and choose the
open branch. If i is paired with j, remove that pair and regard j
as open in the suffix matching. Its unique suffix record has j
in its ordered opens, so precisely one firstContractRecords branch
pairs i with j. These cases exhaust every partition into disjoint
oriented pairs and singletons. The signs and sorted lists recover
uniquely at each step. This is exactly the existing recursion and
does not introduce an arbitrary matching multiplicity.

By (1) every pair of a globally matched record t belongs completely
to one fiber. Restrict its pair list to that fiber, preserve first
endpoint order, retain its opens in increasing local order, and
reindex both by e_c^{-1}. By the preceding existence argument this
is the underlying partial matching of a unique LOCAL actual record
t_c on List.finRange n_c, with its own actual recursion sign.
The local generatedMatch holds for d_c, because a sender and its
acceptor have identical local numbered incidence and an open has
no local pair. In the original actualRecordDecoration definition,
sender is the unique later item of its pair, acceptor is exactly
a second endpoint, and all others are open. These predicates are
preserved in both directions by e_c (actualRecordSend and Accept).
Thus restriction is exact for all three decorations, not an
independent selection of matching signs.

Conversely, from such local matched records and local assignments,
lift all pairs and opens by e_c, take their disjoint union, sort
pairs by their original first numbered endpoint, and sort opens by
the original global numbered order. That is one partial matching
of the original full word, so the preceding recursion reconstructs
a UNIQUE actual global record t, and generatedMatch for the global
assignment follows by the same decoration identities. It is the
record originally selected by d: actualWickDecorationInjective.
Any local unmatched assignment is globally unmatched as well
under (1), because a global match would restrict to an actual
local match. Conversely all local matched assignments reassemble
to a global match, subject to the joint graph signature caveat in
§2. This pays exactly the finite matching-cover/unique reassembly
piece asked for; a selected path does not appear more than once.

## 4. Exact graded sign of the ORIGINAL recursion

Let W be the numbered list, O_t the opens of its record, P_t the
oriented pair list sorted by first endpoint, and let S_t be

    S_t = O_t ++ [i_1,j_1,i_2,j_2,...],

with pairs in their actual first-endpoint order. It is a
permutation of W. Denote the sign of a permutation of distinct
numbered occurrences by the sign of its inversion parity. Then

    t.sign = sgn(W -> S_t).                                 (2)

Proof by the original right-to-left recursion. The open branch
prepends the same i to both original input and output list so
changes no sign. For a paired branch let the suffix record have
ell opens and let j be its k-th open (zero based). Between the
intermediate list (i :: suffix record slots) and the final
record slots one moves i past ell−1 other opens, and j past
ell−k−1 succeeding opens. This is 2ell−k−2 transpositions,
whose parity is k. All later pair blocks remain in their original
order. This is exactly the k sign flips in firstContractRecords.
The empty record has sign +1, completing the induction. This
derives (2) directly from the exact original sign, not from an
independent Pfaffian matching convention.

Let sigma_W be the stable component grouping sign for W and
sigma_O the stable component grouping sign for its global opens
O_t. The permutation W -> S_t can be decomposed as:
1. stably group the original W by the chosen component order;
2. in each component perform its local recording permutation
   W_c -> O_c ++ local pair endpoints (sign t_c.sign by (2));
3. move all ordered pair blocks after all opens and then sort
   those 2-letter blocks by their original global first endpoint;
4. return the grouped opens to their global stable original order.

Every move in step 3 has even sign (a 2-letter block crosses a
single open with two swaps or another pair block with four).
Step 4 has sign sigma_O (inverse sign is the same). Consequently

    t.sign = sigma_W sigma_O product_c t_c.sign.            (3)

The actual assignedTrueKernel at an open is one exterior-degree-1
generator with its actual selected coefficient; at a send it is a
scalar c_i,j(path)/h² and at an accept it is the algebra unit.
Scalar factors can be moved without extra graded signs. The product
of global original surviving opens equals sigma_O times the product
of local original surviving opens in the chosen component order,
by the exterior anti-commutation law. This remains an equality
when repeated target labels annihilate an exterior monomial.
Combining with (3), sigma_O²=1. Therefore at FIXED globally
selected matched assignment and complete actual path labels,

    actual global exterior Wick vector
        = sigma_W · ordered_product_c (actual local Wick vector). (4)

This is a vector identity in the original source, not merely a
matching count: the actualPathAssignmentVector_coeff interface used
in ActualOldPhysicalAssignmentRelabelVectorEq432 identifies its
every original output coefficient with the generatedActualPayload
sum. The original mismatch-zero and decoration injectivity reduce
that sum to the unique matched record (or zero). Separation by
actualOutputBasis then gives precisely the exterior vector (4).

Here each local pair path is the true principal physical covariance
occurrence with the original key, not a truncated numerical
approximation to the global full covariance. The unique matched
record contributions are used before any absolute values or
gauge integrations. If there is no match, the corresponding
vector is zero by the original generatedMatch mask. Formula (4)
is termwise on the selected component class. The original
actualSeparatedPhysicalWickOutput and actualCrossWordSwap prove the
related block-diagonal *formal* contraction case; they cannot be
applied to the full non-block-diagonal physical covariance. The
present argument uses exact record restriction and thus never
asserts their global cross-covariance-zero hypothesis.

Applying the global actualOutputCoefficient to (4) is legitimate.
If the required downstream receiver reads separate local canonical
coefficients, one also uses the usual exterior output shuffle:
for disjoint target basis sets S_c with total union S, the
product coefficient at S carries the sign obtained by sorting
the ordered concatenation of the local target sets into the
global canonical target order. Repeated target keys give zero,
not an extra multiplicity. This is a separate output sign, not
silently a product of positive coefficients. For actual output
supports with a fixed target-site token, different components
have no common target site when those true output tokens were
included in the owner graph. Formula (4) itself needs no such
extra hypothesis.

## 5. Three-list sign and the unmarked cancellation check

For the actual global letter order [R,A,C], let R_c,A_c,C_c be
its separate stable component subsequences. Let I_R,I_A,I_C
count within-list inversions of component order, using the actual
numbered positions. Stable grouping counts exactly these and,
between distinct lists, the entries in the earlier list whose
component is later than the component of the later-list entry.
Thus sigma_W is (−1) to the exact integer exponent

    I_R + I_A + I_C
      + sum_{c>d} ( |R_c||A_d| + |R_c||C_d| + |A_c||C_d| ).   (5)

The inherited U03 key has R empty. Even TOTAL size of every
component is NOT by itself enough to replace (5) by +1. For
example the original numbered order [A_1,A_2,C_1,C_2] with
components {0,2},{1,3}, each of size two, and selected pairs
(0,2),(1,3), has local signs +1 and global sign −1. It is a
literal numbered partial matching of the original recursion;
the two old/comparison list contributions per component are odd,
and the cross |A_2||C_1| term in (5) is one. It is not a claim
that this odd intermediate basis choice is admitted by every
unmarked old/region coefficient parity condition.

For the unmarked direct construction the separate old-basis and
comparison source lane must prove the actual role-component products
before canonical coefficient selection. The exterior OLD basis
coefficient then carries sigma_A=(−1)^I_A, because the concatenated
local canonical old basis sets A_c are stably sorted back into the
one global sorted A. It also carries the sign chi_A of moving the
whole actual contributing old-role factors into component order
before taking their local coefficients. The analogous comparison
coefficient has sigma_C=(−1)^I_C and chi_C from its own actual
raw/comparison component product with the correct surviving
canonical basis order. This uses the actual distinct numbered roles,
not the assertion that arbitrary chosen A,C coefficients factor.
If any repeated/rejected key makes a coefficient zero the original
exterior basis read still has that exact zero.

For R empty these canonical-basis signs multiply (4) to give the
remaining exact sign

    chi_A chi_C (−1)^(sum_{c>d} |A_c||C_d|).                  (6)

Indeed sigma_A sigma_C sigma_W leaves just the cross-list part
of (5). If the selected actual unmarked previous E/K role
contributions are all even and the actual comparison raw
component product can be moved in its even degrees, their
corresponding chi factors are +1. If, additionally, each true
local comparison surviving degree |C_c| is even (or alternatively
each |A_c| is even), the remaining cross exponent in (6) is even.
This is the valid sign-one factorization in that unmarked case,
with the genuine output sign/order still accounted for as above.
The construction lane is deriving these old-basis/half-CAR
premises on the actual source. We have not assumed them here.

For raw/marked branches, the original parity-corrected role and
basis signs must instead be retained, unless the analogous actual
cancellation is proved. The true prefactor h^n in
actualOldLaterInheritedMarkAssignedVector432 can be written
product_c h^n_c because the numbered fibers partition the word;
the original selected graph/log factor G and exponent divisor d0
remain exactly in their original scope, not duplicated once per
fiber by this Wick rewriting. This note does not take the separate
old/region parity, basis-product or raw scalar factorization as
established.

The selected physical path restriction, exact record
reconstruction, and (2)–(5) are independent of the Gaussian
absolute source packing. The remaining actual complete
generated-component coefficients, prior population and local
weight bounds, fit/normalization and strict integrated native
closure have not been supplied here. No change of U03/U04/U1
score.

Replay: `python check_selected_wick_fiber.py` gives the committed
`CHECK-SELECTED-WICK-FIBER.log`: 1116 original numbered recursion
records, 1336 component partitions, 18646 selected internal-match
fiber restriction/reassembly and rational exterior signed products,
including the explicit even-total-sign and compatibility examples.
The exact finite diagnostic complements the general proof; it is not
a proof of the native global history or a physical gauge simulation.

### Native exact sign candidate, independent numbered basis

The direct source-only OriginalActualWickSelectedFiberJan02.lean
also now contains actualFirstContractFullExteriorSignJan02 and
actualWickRecordFullExteriorSignJan02. For any exterior input map u,
the latter proves by the exact original recursion the vector identity

    t.sign · openProduct u (recordSlots t) = openProduct u W.

At each paired branch the actual two-letter paired block commutes
past remaining letters with two swaps per letter; a deeper
firstContract branch gives exactly its original minus sign. The
proof does not infer sign from a possibly zero physical exterior
word. To read the sign itself, specialize u to the independent
numbered input basis signedBasis S and take W strictly ordered
in that numbered alphabet (as in List.finRange). Its full exterior
basis coefficient is exactly 1 by the original actualSortedOpenBasis.
The accompanying sign-square recursion gives t.sign²=1, and
actualWickRecordCanonicalSignJan02 then identifies t.sign with the
actual original canonical exterior coefficient of recordSlots t
on the full numbered input basis. Only after establishing this
independent numbered sign may one map into the original physical
signed output space. Coincident physical coordinates or selected
targets do not identify numbered letters; a genuine repeated
exterior target gives zero under the physical map, without changing
the numbered sign formula. These exact native statements remain
source candidates pending their original 851 dependency replay.

### Full selected post-role product sign

The original actualSelectedPostRoleValue432 has three cases:
D graph, literal scalar times its two signed exterior endpoints;
closed SLog, scalar; other role, unit. Every one is EVEN,
including on a component containing odd marked Wick output.
This is a fact of the original post-role monomial, independent of
its numerical coefficient or output-site support. Moving its
two-letter block across any surviving Wick letter involves two
exterior swaps, so it costs +1. Collisions make both products zero,
not an ambiguous sign.

For a fixed original global selected branch, write G_all for the
product of its genuinely ordered post-role occurrences and G_c
for the ordered restriction to its component c. Because each
post role is even, grouping these original role occurrences
changes no sign. Moving each G_c to precede the corresponding
local exterior Wick vector W_c similarly changes no sign, even
if W_c has odd degree. Hence, in the same fixed component order
and on the same actual selected occurrence labels, (4) implies

    G_all · W_global = sigma_W · product_c (G_c · W_c).     (7)

The full D-path coefficient h² and every SLog scalar are retained
once with their original selected role; no new sum is inserted.
Any other original shared scalar, such as the selected exponent
divisor d0, remains in its original scope and is not copied into
each factor by (7). The canonical output coefficient introduces
the actual exterior sorting sign on the unique supported output
allocation proved in ACTUAL-SELECTED-COARSE-OUTPUT-ALLOCATION.
The input canonical-basis signs and odd role signs still follow
(5)–(6) and are not dispensed with by this property of G.

The joint global graph signature compatibility remains as in §2.
Equation (7) is a termwise exact original selected algebra
identity; it does not assert factorization of a graph-dependent
signed SUM, a physical gauge law, or any cap. The native source-only
post helper now also gives the even role/open-word commutation
and actual ordered post-role permutation/grouping identities.
The updated diagnostic evaluates every selected 18646 original
internal-match case also with exact rational nontrivial even D
post and closed scalar roles, interleaving the original post
owner order and allowing physical exterior collisions. All
18646 full post/Wick signed products agree with (7).
