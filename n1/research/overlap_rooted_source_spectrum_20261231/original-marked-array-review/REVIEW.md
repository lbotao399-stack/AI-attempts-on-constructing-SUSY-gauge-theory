# Independent native-Dot audit: literal numerical Wick record budget

Operator Renko6626. Separately assigned native Dot reviewer, same-family
AI scope review, not external human or cross-family scientific acceptance.
Owner PR #1639 physical source formalization, supporting Issue #1655.
No Codex, remote writes, original candidate edits or scores changed.

## Verdict

**PASS, finite numerical/positive record precursor only.** Exact literal
donor ordered Wick list, distinct retained signed keys, and complete
positive pair row and open-slot caps imply the stated no-factorial
weighted record sum. The specialized actual continued rectangular
matrix calculation gives a genuine finite numerical record budget.
This is NOT yet the original physically decorated path sums, actual
full held joint histories / connected rooted-array bound, or normalized
filled source needed by Limits §5. No counterexample to the physical
route or proof of its complete producer is claimed.

Pins: actual owner Lean 4.32.0 and Mathlib
81a5d257c8e410db227a6665ed08f64fea08e997. Primary Regions
12b8fbc35cb90ba60fa0fa61975948fdc33c61af §2(2) and §3, original
rectangular determinant 99ccc444c8cc938df7160bc6f07061d8c77ef898,
Fixed marks 8f15ec7cbb92f9f578b34d0b69d17cec24aed34b, Connected
410a60374454c009fc491f795d845805283f7f17, Products
6e9b4c707fe61b3e652d119cd70eb058fc749b41, Limits
6cb1cb6755310124994ad9b99596bf95b2c66336. Read actual original
Regions directly. Prior marked donor sources from exact pin
e6fcc9447fba0cee857f2867d992d46d0c959f77; checked each source git
object matches local donor-original bytes and exact path at that
commit, and the adapted import-only headers have unchanged remaining
proof bodies. In particular:

- OriginalActualWickOrderedRecords851: e9d20db98ae41573bad4d99db898122f2754722f
- OriginalActualWickRecordCoverage851: d627f83e4e5eb0835bb93a8528c1b3ff029f91e5
- OriginalActualRectangularThreeListContraction948: 3179676e7d00cf19a4e6b7ac5694b2cfaa56b34d
- OriginalActualThreeListArgumentMatrices948: bea7b8104edfca554ddd3551b614544a94445170
- OriginalOffcapInheritedThreeListPair948: **708413938b3b38882347831aaeefa38b1be1f93b**.

Small documentation correction: author's new README line 25 prints a
malformed truncated offcap blob, 708413938b3b38882347831aaeefa38b1fe93b.
The exact correct 40-hex blob above matches prior DONOR_PINS.json,
the actual Git blob and donor bytes. No proof, source lock, or import
discrepancy. Do not edit the immutable author lock silently; use this
correct pin in review/archive or explicitly regenerate the documentation
lock if corrected.

## 1. Literal ordered recursion and coverage

Inspected actualWickRecords donor definition: for suffix record t,
`extendFirstRecord i t` either keeps i in front of t.opens, or
uses firstContractRecords i t.opens with a single pair (i,j),
removing exactly the selected surviving open j, preserving all other
opens in order, prepending that pair to old t.pairs and multiplying
the signs. The first-killer recursion enumerates j at the front with
sign +1, then recurses past j and negates sign. It does not generate
pairings by permuting arbitrary labels or binding all words to a
site. Donor `actualWickRecordSlots` proves every recordSlots =
opens ++ pair endpoints permutes the original ordered input list.
When actual input keys are Nodup, actualRecordNodup proves this
combined list Nodup and hence opens.Nodup. Distinct-position scope
essential, not inferred solely from site coordinates. The original
source discards zero repeated signed monomials and resolves canonical
raw comparisons before using this property; current theorem requires
the resulting retained keys explicitly. It does not itself carry out
all original raw reductions and repeated occurrence support merging.

Given nonnegative pair price P and per-input-slot open price A,
recordBudget is exactly product of all remaining open prices once
times ordered pair price product once. No sign in this positive
budget because actual Wick sign norm=1. Pair may be asymmetric; the
recursion retains sender i, target j exact order. For common
inflated reserve q, uniform record weight is q^#opens × pairProduct P.
`firstContract_budget_exact` is polynomial identity
q × sum of first-contraction record weights =
q^length(suffix opens) × sum of P(i,j) over these actual open entries.
Literal suffix recursion removes one reserve; q=0 allowed in this
multiplied identity, including empty suffix. The
`extendFirst_budget_exact` identity gives q×sum of extended record
weights = [q²+sum P(i,j) over t.opens] × original t record weight.
Old pair products retained exactly and no division by an individual
record weight (which may vanish).

For q>0, nonnegative P and actual complete finite signed row sum
≤B, distinct opens permit identifying map sum with the Finset sum
over actual open keys and bounding by the whole row. This costs
one row B even when many possible partner slots, no factorial/
site multiplicity. Thus each extension costs q+B/q times its own old
positive record weight. Summing literal flatMap and induction on
word gives uniformWordBudget≤(q+B/q)^d. Here d is original retained
word length. A(i)≤A0≤q and P nonnegative justify recordwise inflation;
q=A0+sqrt(B)>0 when B>0, B/q≤sqrt(B), and
q+B/q≤A0+2 sqrt(B). The bound is (A0+2 sqrt(B))^d, exactly over
the donor actual list including record multiplicity. Empty word
unit and A0=0 permitted; B can inflate to≥1, as physical source.
The row proof fails without distinct retained signed labels and
our independent explicit test without that hypothesis indeed exceeds
the asserted bound, so this hypothesis is essential rather than
ignored.

## 2. Open-coordinate resolution and actual rectangular numerical case

resolvedCoefficient(c,O,r,z) =
r.sign · pairProduct(c,r.pairs) · ∏_{j:Fin opens.length} O(z_j,opens[j]).
This is the expansion coefficient for each literal record and ordered
choice of coarse component for each open slot. Record sign preserved
before norms (actualWickSign=norm1). The sum includes all functions
z:Fin opens.length→Q, even when two choices coincide; no unjustified
same-output restriction or deduplication. In a genuine exterior
basis, identical output component products may vanish by alternation,
and distinct records may interfere; the checked budget is of the
pre-interference resolved coefficients, a nonnegative upper
majorant rather than equality to norm of the combined exterior
polynomial after wedge reduction. For scalar h≥0, weight h^#opens
moves into each open factor. Fintype.prod_sum on independent options
proves exactly the product of column absolute sums; pairProduct_norm
and unit sign norm show resolvedBudget =
wordBudget (|c(i,j)|) (h∑_z|O(z,i)|).
The equality is algebraic in h (no extra h≥0 needed to prove it);
nonnegativity when applying the bound explicit. No average of
records or independent coefficient copies.

NativeOccurrence N = Fin 3 × Bool × Paper.Component N, with actual
Paper.Component N = Lattice N × Fin4 × Fin3, Lattice N=Fin4→ZMod N.
Thus finite list tag (raw, inherited, comparison), creation/removal
Bool, native site, spin and colour. Different signed/list labels at
one physical site remain different keys. NativeRoot is just site
projection, not identifying keys by root. Actual continued numerical
pair uses donor orderedContract M X Y=(Y M X)^T+Y(1−M) X, then
continuedPair with same-list antisymmetrization (cij−cji)/2
and unchanged mixed ordered entry. Inspected donor proofs:
rectangular_contract_bound consumes actual numerical row AND column
bounds of M,1−M,X,Y and yields 2 y b x on ordered C by multiplicative
matrix row bound/transpose. continuedPair_row_le costs another 2
for safe old row+column contribution, giving 4 y b x, inflated
B=max(1,4 y b x). This needs both old row and column since first
term transposed; no false assumption M, P projection/off-cap
idempotence. Signs in actual continued ordered contractions match
the pinned donor ordering, not separately symmetrized mixed blocks.

The final actual_rectangular_marked_budget assumes the complete
numerical open sums ∑_z |O(z,i)|≤s and h≥0; A0=h s,
hA≥0, B≥1. It uses same M,X,Y,O and actual retained word for
every record, yielding (h s+2 sqrt(B))^d. When h>0 (physical source
h≥1), divide by h^d for relative per-letter Regions(2) price
s+2sqrt(B)/h. No division at h=0; finite numerical theorem includes
h=0 validly. This is an exact algebraic finite numerical relation,
not proving the actual source's s_L=O(L^-3/2), connected positive
length weight, raw deletion factor, derivative weights, or full
history coupling. O may be interpreted as actual open-coordinate map
when separately supplied; theorem defines and bounds its
resolved coefficient labels and does not itself prove an arbitrary
O equals every actual physical E_H open kernel. Likewise supplied
M,X,Y must still be tied to the actual held original arguments by
physical producer and prior roster facts. No use of altered hard-two
matrix law or unrelated effective graph as substitute; no independent
averaging between entries or between records.

## 3. Source wall and method-level obstruction

Primary Regions §2 explicitly states original signed labels distinct
after discarding zero exterior monomials/reducing raw canonical letters,
with all target list labels, signs, sites, spin, colour retained.
It requires connected-length weighted **complete** open/contract
kernel sums on a common held assignment, including true partner
support/label choices; step (3) also multiplies actual rotation change
factor and raw deletion allowance, subsequent §3 attaches complete
decorated supports and joint gauge conditional integration. The
new generic literal positive row theorem can be used if each P(i,j)
equals actual positive sum over retained path coefficients with
real support/length/derivative weights, after original grouped
cancellation. Numerical norms of continued entries are a valid
finite weaker precursor, not automatically these positive path sums.
Actual record coverage gives no control of all root-wise evaluated
label-set sums, full regular/exceptional arrays or link dependencies.
No proof of original-to-altered hard-two binding, no independently
averaged coefficients inserted.

The method-level netEntry_no_absolute_bound exhibits a and −a
with exactly zero net and arbitrarily large absolute sum (a=|B|+1).
This correctly proves nonimplication for two distinct retained
contributions; does **not** assert physical occurrence of such
unbounded paths, or permit splitting terms requiring grouped curvature
cancellation before abs. Actual complete path producer must retain
all queries/flags/old graph/shared history and prove per-held-
assignment weighted row/open estimates plus corresponding
derivative/tail/support costs. Then source needs actual same-law
rooted sum and joint conditional integration (not products of
separately averaged entries), full original multilinear occurrence
cost and same vacuum lower uniform in volume/depth in Limits(6).
These are genuine remaining physical work. This proof only addresses
the finite one-word numerical layer; no original physical
UniformTranslatedProductBound or Step17 completion follows.

## Independent exact finite regressions

`check_record_budget.py` independently enumerates partial matchings
by first available position, computes signs by inversion count of
open list followed by ordered pair endpoints, compares to suffix
first-killer recursion; exact Fraction arithmetic, distinct signed
keys, nonuniform positive prices, repeated-key failure scope,
q=0 and even q<0 for multiplied algebraic identity. Real rational
matrix sample is exact subcase, true original continued contraction
with independent coarse-coordinate choices, all h≥0 including h=0.
Counts in final-regression.log: 162 complete roster/sign comparisons,
20,088 distinct-slot/forward/row checks and records, 50,688
exact first/extend identities, 486 whole-word bounds, 64 continued
both-bound cases, 11,520 open-resolution record sums, 672 resolved
word bounds. Eleven mutation/scope discriminators: omitted consumed
reserve, ignoring Nodup, site-only dedup, forcing common output,
dropping repeated output choices before norm, erasing pairing sign,
row-only instead of row/col, transpose omission, sym instead of
internal antisym, antisym of mixed in place of ordered, net-entry
norm used for distinct absolute path amplitudes. The first mutation
test for transpose omission had a symmetric fixture and therefore
did not discriminate; corrected to a nonsymmetric one and all final
tests passed. Preserve initial failed fixture log as test debugging,
not candidate proof failure. Finite regressions supplement actual
Lean results, not a proof of physical estimates.

## Final exact strict replay

Both final locked modules rebuilt independently with strict
`lean -j1 --trust=0 -DwarningAsError=true` and isolated replay-oleans.
All final source manifest entries, prior occupied-marked-bridge
source/replay/dependency locks verified. All donor originals checked
against exact pinned source Git objects and adapted copies differ only
in recorded import headers; old donor cached oleans pinned by prior replay
lock. The two new files exact SHA256
53226932c61c4a64ca0c988be3416a85b139b312a29e36d878ed419898f27ba2
and 97299cddfc66914640692de48cdb572b25935182f342a1257423b16b5f23d2a7.
Expanded Audit.lean independent strict run matched precisely **27**
unique named declarations (24 standard-only propext/Classical.choice/
Quot.sound, 3 axiom-free); no other axiom or sorryAx. Logs and review
manifest contain evidence, generated binaries excluded. The original
locked README typo above is recorded separately, not edited.
