# Unique actual selected coarse output allocation on true projected components

Li Botao, project owner; OpenAI Codex U1/formal lane, 2 January 2027
UTC. This is the output-allocation leaf downstream of the exact
selected Wick restriction (ACTUAL-SELECTED-WICK-FIBER-RECONSTRUCTION).
It uses the current construction lane's explicit global incidence
source ActualExplicitGlobalSlotIncidenceJan02.lean (branch
2b9da42…, exact blob ecc88b03bde907841af685494a1cee1beb9f3080),
not an assumed separation of signed output labels. The original
graph/support source is pinned main 45ce403: the ordinary projected
window donor OriginalActualOrdinaryProjectedComponentWindow851.lean
blob c3e5606ada6de148d95a1ae0b023092fd6d62496, and the actual per-owner
decorated read ActualOldOrdinaryPerOwnerDecoratedGraphReads432.lean
blob a9f5eb479b4decbec81ced4b6067712a3e5d6ce0. No U score.

## 1. The actual support separates sites, not just output slots

For one selected original physical assignment d with key, OP,CP and
owner map as in the preceding Wick proof, use the exact
actualExplicitAssignedSlotSitesJan02, which includes the actual
chosen open output-site token

    .coarseSite (actualOldComparisonUnderlyingCoord432 p.1).1

for the chosen open p. The token records the physical coarse SITE
of the original signed spin/color output key. It is present also
for a zero-link/identity path. The theorem
actualExplicitOpenOwnerOutputMemJan02 gives its membership in the
actual owner's explicit read list. This list is appended to the
original base read list before actualOldOrdinaryDecorateOwnerRead432,
so the theorem actualOldOrdinaryDecorateOwnerCoarseSite432 places
the corresponding native site in ordinaryOutputCompleteSupport L
of that owner. The latter is the original full projected support:
fine read parent image plus original output support. It retains
all raw repair, covariance, deleted comparison, window, guard,
negative/priority/frozen and tagged physical reads, not merely the
surviving open output labels.

Let D(r) denote exactly this decorated owner support for each original
owner r. The actual graph is actualOrdinaryProjectedComponents D L.
It is the genuine mixedPackingGraph of these complete projected
output supports. If one native coarse site x occurs in both
ordinaryOutputCompleteSupport L (D r) and ordinaryOutputCompleteSupport
L (D s), the actual theorem actualOrdinarySharedOutputRead_join gives
Reachable r s, including r=s by reflexivity. Thus distinct true
components have disjoint COMPLETE projected output site supports.

In particular two selected opens with the same physical output
site, even with different signed spin or color keys, cannot belong
to different true components. This is a structural read fact, not
a statement about any coefficient being nonzero or an estimate on
a normalized correlation.

## 2. Unique output basis allocation

Fix the actual component map g:Owner→Γ with
g(r)=g(s) iff the above actual projected graph has Reachable r s.
For c in Γ let

    Q_c = union over r:g(r)=c of ordinaryOutputCompleteSupport L (D r).

The previous graph join gives Q_c∩Q_e=empty for c≠e, because a
common x would be in two owner supports and join their owners.
This is exactly the original graph, not a second constructed graph.
Any chosen open from component c has coarse site in Q_c.

Let B be one fixed global requested canonical exterior output basis
set (Finset of the original SignedSlot (Slot M.val)). Define its
physical output fiber by

    B_c = { z∈B : toNativeSite (actualOldComparisonUnderlyingCoord432 z).1 ∈ Q_c }.

The B_c are disjoint. If every member of B has its site in at least
one Q_c, their union is precisely B. Moreover any purported supported
allocation F_c with union B and with all output sites of F_c in Q_c
must equal B_c: a z∈F_c is in B and supported in Q_c; conversely
z∈B_c belongs to some F_e by the union, and the shared site forces
e=c by the disjointness of complete Q supports. There is thus
no sum over assignments of target color/Spin labels to candidate
owners or components once the actual global selected graph is fixed.
Within one component, the eventual local output coefficient retains
the actual full local basis set and its original canonical sorting
sign. If different selected labels have the same signed output key,
the original exterior collision gives zero; equality of SITE alone
does not force collision, it only joins the original graph owners.

Existence on a contributing selected term needs no extra support
hypothesis. In the actual source matched record, the exterior part
is one selected ordered open word times the actual scalar (original
pair/other scalar and all physical factors). Original
ActualExteriorCoefficientRead851.actualCanonicalCoefficient states
its canonical coefficient at B is zero unless canonical sorting
succeeds and the sorted word has exactly B as its Finset. Its
actualCanonicalOpenData gives a permutation of the original unsorted
word. If a scalar multiple of that selected word contributes
nonzero to B, every requested output key must occur in that word.
Each such occurrence has its own selected owner and exact coarse
token, hence belongs to some Q_c by §1. This yields existence and
the unique B_c above. If B contains a site outside the union of Q_c,
the selected term is zero; it cannot be rescued by choosing another
allocation. The output shuffle sign is precisely the one in the
preceding Wick note and is retained.

This conclusion is for one original d/global selected signature and
its actual complete support sets. One must not identify component
sets across different selections or assume arbitrary products of
locally chosen graphs have the same global signature. The selected
graph fixes the allocation; the joint signature compatibility
condition of the preceding Wick reconstruction remains. No new
physical probability, graph support deletion, mass gap, or actual
all-depth fitted construction is inferred.

## 3. Full original D postoutput × selected Wick vector

The current original global selected source also multiplies the
postgraph/log vector G on the left of the physical Wick assignment
vector. One must not pretend every final output of G*Wick comes
from the Wick open word. The direct source
ActualOldSelectedGraphScalarBasisPrice432.lean (blob
ddacc76e146e603d8036dc547eb4e9de81e4eab8) identifies the exact
post-role value:
* none: algebra unit, no exterior letter;
* selected D graph path p: h² times its actual D.coefficient,
  multiplied by the ordered exterior word [.inl p.1,.inr p.2.1];
* selected SLog closed scalar: scalar alone, no exterior letter.

Thus every actual selected D postgraph copy supplies exactly the
two actual coarse signed endpoint slots. Their physical coarse
SITE tokens, obtained by the same
actualOldComparisonUnderlyingCoord432 projection, must be attached
to that exact numbered post owner at pregraph assembly. The original
ActualOldSelectedComponentPostReadRegistry432.lean (blob
8429679c012c55bad3a8e8ad4024ca73798fe75b) retains the full
rGraph/rScalar path read of that selected role. The current
construction masterPreReads and actualExplicitGlobalBranchBaseReads
use actualOldSelectedPostRoleOfKey432 for that same numbered key.
The direct post output helper in
ActualExplicitPostOutputFiberJan02.lean reads the additional
explicit endpoint tokens from exactly those chosen roles. If their
endpoints are already in the original full readBase/rGraph support,
union is idempotent. Otherwise this is a necessary structural
attachment before the actual projected graph. It is not legitimate
to claim that missing endpoint support cannot affect the current
component partition. In neither case is it an extra numerical path,
new gauge probability or selected h² factor. Closed SLog has no
endpoint exterior word and emits no output token from this helper.

The genuine selected post-role value is the one provided by
actualOldSelectedPostRoleOfKey_value432. Preserve its actual global
numbered role order and complete scalar/path coefficients. Induction
on that exact original list gives the post-role product equal to
its scalar product times the exterior word formed by concatenating
the exact two-letter D words (none for scalar roles). The original
Wick source ActualSignedWickAssignmentRead851.actualAssignedKernelProduct
gives the same scalar-times-open-word identity for an actual ordered
open/send/accept assignment. In the actual matched record sum
only generatedMatch records contribute; each has the same selected
open word, multiplied by its native pairing sign and exact chosen
scalar coefficients. Unmatched records contribute zero. By the
actualPathAssignmentVector_coeff interface and the separating true
exterior basis, the whole selected physical assignment vector is
therefore precisely one scalar times its chosen ordered open word.

Consequently the original G * actualPathAssignmentVector, in that
order, is one scalar times the actual concatenated
[post D words, Wick open letters] exterior word. The given original
external exponent divisor and other prefactors remain in that
single source, not independently duplicated during output
allocation. Apply the exact canonical coefficient theorem to this
combined selected word. Every coarse signed output key of a
nonzero global canonical coefficient comes either from an actual
D post-output at its true owner, or an actual Wick open at its
true owner. The explicit post endpoint token support and the
previous open token theorem put each site in the unique Q_c.
Thus existence plus uniqueness of the global B allocation applies
to the full combined selected post/Wick output (not Wick alone),
subject to the actual post endpoint tokens being in the baseRead
used by the actual graph. The helper makes this condition literal
when appended to the original master and branch reads; it must be
installed by the construction lane rather than assumed. No
independence of true graph signatures, prior basis source
factorization or complete local source cap is inferred.

## 4. Native source candidates and finite diagnostic

ActualExplicitOutputFiberJan02.lean is the direct original source
candidate importing the construction lane's exact global incidence
module and original canonical coefficient module. It contains:
literal output-site support membership and shared output-site join,
complete component support disjointness, unique output basis
fiber among all supported allocations, and the direct original
canonical coefficient nonzero → requested output occurrence →
actual supported basis allocation exists and is unique. It also
binds the actual generated payload and exact physical
actualPathAssignmentVector to its original open word using the
existing actualAssignedKernelProduct, unique matching mask and
actualPathAssignmentVector_coeff. The adapter join on the original
actualProjectedDecoratedComponents is included explicitly.

OriginalActualWickSelectedFiberJan02.lean is the separate exact
native source candidate importing the original Wick uniqueness and
generated-base modules. It constructs the actual filtered local
record by induction over the exact original firstContractRecords
and suffix-first actualWickRecords recursion, proves uniqueness of
the filtered opens/pairs, preserves decoration on each kept numbered
position, and obtains the genuine original local Fin record via the
order-preserving fiber enumeration. ActualPhysicalSelectedFiberAssignmentJan02.lean supplies the native
dependent Path-choice restriction/lift/reassembly on a literal
numbered fiber enumeration, with local/global inverse identities
and internal-send condition. The exact global sign remains as
proved in the preceding mathematical note. A complete integrated
native matching/path/graph receiver remains to be connected.

ActualExplicitPostOutputFiberJan02.lean supplies the direct
post-role word and explicit actual D coarse endpoint tokens, and the
combined selected post/Wick output allocation theorem with the
genuine post endpoint membership premise in the same pregraph
base. This premise is discharged by appending the helper to the
original per-owner reads, not by changing the physical path.

These exact native candidates are not claimed strictly replayed here:
the current original 851/construction dependency closure is not
available in this lane's isolated 4.32 build. A source candidate
is not a completed U03/U04 formal gate. The companion exact
finite diagnostic verifies graph-site allocation and signed basis
cases on literal site tokens independently of physical coefficients.

Replay: `python check_selected_output_fiber.py` gives the committed
`CHECK-SELECTED-OUTPUT-FIBER.log`: 10,000 exact covered/uncovered
output cases, 15,690 shared coarse-site/different signed-key
inter-owner joins, 4,286 collision-free and 714 repeated-signed-key
words, with true two-letter D postoutputs before Wick opens and
closed SLog/none scalar only. This is a finite structural check,
not a completed native replay or a sample of the physical measure.

### Exact registry adapter

The source-only post helper now includes the direct actual read
registry adapter. At a genuine indexed graph path (i,j,p), use

    rD_withOutputs i j p
        = rD i j p ++ [.coarseSite i.1, .coarseSite j.1].

Its actualSelectedPostRoleReads_withOutput_eqJan02 theorem states
the exact original actualOldSelectedPostRoleReads432 using this
adapter is the old role read list appended with
actualSelectedPostOutputSiteReadsJan02. None/closed scalar roles
append nothing. The companion membership supplies the exact true
graph output token for the selected original role. On master and
held numerical charts whose path source identity preserves the
same actual endpoint key, append these identical two tokens to
each equal original read list. Their equality remains unchanged.
Apply this adapter at both masterPreReads and the actual global
branch's rD argument before projected graph; no further coefficient
or query weight is introduced. The actual native integration is
for the construction lane (source-only candidate here).

The even structure of each actual D post-role and of scalar/none
also gives the precise termwise full post/Wick grouping sign:
see equation (7) in ACTUAL-SELECTED-WICK-FIBER-RECONSTRUCTION.
The exact source-only post helper has an even-role permutation
theorem. This is a separate algebra proof, not an inference from
support separation alone. The global signature condition and all
genuine scalar/path factors and output sorting signs remain.
