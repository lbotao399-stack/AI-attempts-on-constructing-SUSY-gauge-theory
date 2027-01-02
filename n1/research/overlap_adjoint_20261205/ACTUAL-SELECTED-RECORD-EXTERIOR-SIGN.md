# Actual selected Wick sign, before numerical integration

The original tracked OriginalActualWickOrderedRecords851 does the
first-killer recursion from the right. Every original record retains
opens, pairs and sign. For every generated record t on the literal
ordered input w, the exact exterior identity is

    openProduct(u,w) = t.sign • openProduct(u,t.opens ++ pairEndpoints(t.pairs)).

The empty record is the unit. If the first input survives, prepend the
same generator to the tail identity. If it contracts, only the tail's
surviving opens are considered. The firstContractRecords recursion has
a leading (i,j) case, with sign +1; moving this ordered pair to the end
of the surviving word incurs two swaps per letter. Every skipped
surviving j incurs exactly one minus sign, since i and j anticommute.
This proves the one-contraction identity inductively. Apply it to
i::tail.opens, carrying tail.pairEndpoints unchanged at the end; the
original pair list is q.pairs ++ tail.pairs, and its original sign
is q.sign * tail.sign. All scalar factors commute. No other sign enters.
The Lean source candidate uses the actual declared exterior recursion,
not an abstract pairing enumeration or postulated matching sign.

For a genuinely selected matching with unique numbered input labels,
this identity characterizes the sign as the parity of moving the input
to the concatenated actual open list and ordered pair endpoints:
evaluate at the canonical full basis, which is nonzero. The actual
strict record coverage establishes the permutation. For component
restriction all pairs lie inside their actual component, every local
input is the original ordered subsequence, and every local record
is the original generated record on that subsequence. Let ε_in be the
shuffle from concatenated local inputs to global input; let ε_open be
the shuffle from concatenated local surviving open lists to the global
open list. Pair blocks contain two entries, hence every swap of a
pair block with another pair block or with one open letter is even.
Applying the identity to the global record and each local record gives

    sign_global = ε_in * ε_open * product(sign_local).

This is exact regardless of interleaving. In the actual selected Wick
vector the opens carry the physical open-target map, so permuting them
by ε_open multiplies the exterior product by ε_open (also when a
physical target collision makes it zero). Hence ε_open cancels the
record-sign correction, leaving precisely ε_in. The selected numerical
scalar product restricts termwise because each true send endpoint and
accepted partner lie in the same genuine physical component, with the
actual original dependent open/pair label unchanged. This gives the
selected path vector product with its exact input shuffle, not the
incorrect uncorrected product of independently chosen matchings.

For the actual later input [A,C], ε_in is the product of the A and C
basis shuffles and the crossing sign from moving C blocks past A
blocks. Every true regional comparison word is even, including actual
CAR removals, so that crossing sign is 1. The chosen incoming marked
basis product supplies the A shuffle and the external Koszul shuffle
by the original combined-even donor; the original comparison symbol
supplies the C shuffle. The A and C shuffles cancel ε_in exactly.
The original D blocks are degree two and commute through any selected
Wick output; SL and all numerical owner/current/ratio products are
central. The surviving external Koszul factor and actual final exterior
basis shuffle remain once. This describes the genuine selected branch
reassembly, conditional on the actual per-role source read equality,
local combined parity and original population/compatibility receipts.
The source candidate is uncompiled; no U score is claimed.

The actual selected post type is precisely Option (graph key ⊕ scalar
key). The additional ActualExplicitSelectedPostEvenProductJan02
source derives each actual original role as its physical coefficient
times its fixed word, with graph word [creation row, annihilation col]
and scalar/identity empty. Its list permutation theorem uses pair-word
commutation, not a commutative exterior algebra assumption. Thus original
numbered post lists can be regrouped across the same actual component
fibers once their pre-existing literal read equality is supplied.

ActualExplicitSelectedMarkedParityJan02 gives the source-level direct
parity route: strict original record coverage has
length(opens)+2 length(pairs)=length(input), and generatedMatch says
open iff this original slot survives. The actual original
actualAssignedOpenWord432 is precisely the filterMap of open targets,
so its length equals the actual record open count, including repeated
physical output labels before canonical collisions. Post D adds two and
SL zero. Therefore whenever the local selected canonical output is
nonzero, its parity is the original selected input parity. If actual
predecessor E/K marked coefficients are combined-even and the original
regional comparison word is even, the chosen incoming first signature
has parity equal to the number of its odd external markers, and so
does the actual local output. Empty factors and zero-length words are
not excluded. The subsequent normalized integration, connected log,
and K restore multiply/add such homogeneous coefficients and preserve
this parity, provided external mark provenance is disjoint as already
proved in the master. This supplies the exact induction argument, not
an independent parity postulate on current physical emissions. Source
candidate uncompiled.
