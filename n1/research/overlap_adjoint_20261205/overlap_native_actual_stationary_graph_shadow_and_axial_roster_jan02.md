# Physical degree-row shadow and finite axial occurrences (Jan 2)

Scope: actual original old one-site stationary recursion, without a physical mass gap. This supplies a bounded geometric candidate for the missing canonical finite axial graph roster and proves the analytic one-fold price. It does not assert definitional equality with the untracked imported runtime key, or a native replay receipt.

## 1. Literal source and distinction

At main `0aaaa2bcfc610ded9eafad8036c438bb4ea571a0`, the tracked
`dot_actual_old_flat_wave_and_tag_source_20261231/B7ActualOldOrdinaryStationaryMeasuredFromPhysical432.lean`
uses `T.measuredY1`, the complete varying projected `T.G1 inc`, and
`T.measuredResidual2 inc` in that order. Its `measuredGraphData`
uses `ActualOrdinaryStationaryPhysicalTemplate.CanonicalGraphKey k inc` and
`canonicalGraphDecode` for k=1,2. The definition is imported from
`ActualOrdinaryStationaryMeasuredFromPhysical432`; no file with this basename
was located in the tracked tree. The tracked old physical stationary wrapper has
arbitrary key types and decoders. Neither finite cardinality nor injectivity
follows from that interface.

The tracked `ActualOldStationaryMeasuredDegreePhysicalPrice432` and
`ActualOldStationaryMeasuredDegreePositiveMass432` use a literal raw tensor
`B i j p.endpoint p.arg colors c e`, repeated for *every actual selected
hit occurrence*. The positive geometric measure includes this repetition
and the actual degree-length exponential. Bounded signed entries do not
imply bounded measured occurrence mass.

The original mathematical roster, however, is explicit in November donor
`6ca21d98b4022263fd7f2a3de5b5913b8495ee02`, Lemma 119.1 pp 961--963:
two fermion nodes, one or two ordered based curvature slots, each a
plaquette or a period loop; root radius r for a plaquette, full gauge
period for winding; length m is endpoint distance plus slot radii. Its
norm is the supremum of the row sum of (1+m)exp(am) times absolute
multilinear coefficients, and similarly for the reflected column (119.2).
This is finite periodic data, not a claim that individual cover paths
have only minimal lifts. The signed countable band/graph paths supplying
the numerical derivative must still be converged with their true lifts
and AP signs before measuring the periodic tensor.

## 2. Explicit finite incidence candidate: occurrence, not distinct face

Fix actual periodic side n and root u. At every site use a deterministic
shortest signed coordinate route (first axis first, fixed tie rule); do not
identify opposite oriented paths or winding. For every actual ordinary
positive link e=(v,mu), let r be periodic max distance from u to v.
Form the closed walk root -> v, then e, then the reverse canonical
route from root to v+mu. Its lifted word has length at most 8r+5, hence
at most 9(1+r).

Bubble sort its signed steps by axis, retaining the order of the individual
adjacent transpositions as an ordered list. Swapping adjacent orthogonal
signed steps records the elementary oriented square given by the original
two-step route followed backwards by the exchanged route. In the final
axis-sorted word cancel inverse consecutive steps. Each remaining run has
length a multiple of n, because the original walk is closed on the torus.
Record one oriented period occurrence per full run period. Each actual
swap and period is tagged with its distinct ordinal, including repeated
same square and opposite orientation. No deduplication by physical face.

As identities of *linear* oriented link currents,
```
rooted link loop = sum(sorted-swap square currents) + sum(period currents).
```
Each square current can be represented by a based loop: append a root
transport to its base and reverse it after the square. Those connector
currents cancel linearly. The same applies to a period. The total number
of occurrences is at most 4(9(1+r)+1)^2, the radii at most 9r+10 (a nonzero
period requires n at most the walk length). Each orientation sign is ±1.
This is a constructive finite proof of the donor's bound, for a fixed
canonical choice. The finite exact test uses integer link-current vectors
on periodic tori and retains winding and repeated occurrences.

For fixed fermion endpoints i,j choose the same actual endpoint route
as the adopted stationary representation. A canonical degree-k key is
the tuple (ordered raw link arguments e_1,...,e_k, ordered occurrence
indices s_q in the complete rooted incidence list of e_q). Include the
endpoint route key when multiple routes are actually registered. At the
candidate's one-route construction, the endpoint route is fixed, otherwise
one must retain each true endpoint occurrence separately. The key is a
finite dependent sum/product over the finite physical lattice, directions,
and occurrence lists. Its identity is the *ordinal tuple*, not the decoded
physical loop. Its size is a product of the actual list lengths, not of the
distinct loop values. Tensor coefficients are read once for each such key.
This candidate uses normalized signed based-curvature functions (the
existing actualOldStationaryBasedValue convention) and actual endpoint
transport. It is not a substitute for a different native incidence list:
adoption must prove exact occurrence/route equivalence, including geometry,
sign, tensor argument, full query list and weight.

## 3. Exact shadow induction and one-time price

Let J_k be a direct curvature coefficient row in the donor representation,
with endpoint transport and actual ordered k slots. Its homogeneous term
has k *linear* oriented loop currents and identity endpoint transport.
Denote the raw multilinear row by H_k, in the same symmetrized Taylor
normalization as the physical measured derivative. Polarization proves
equality of actual ordered raw coefficients: each slot is composed with
the corresponding linear circulation matrix. Do not compare an ordered
nonsymmetric array to a symmetrized derivative without the finite
permutation average; the average has norm at most one, and introduces no
new factorial. AP signs remain in the measured graph and endpoint
translation; they are never removed by replacing a lifted band path
with a shortest path.

For a direct term of length m, each ordinary plaquette current has 4
signed link occurrences, and each winding has n ≤ m. Thus expansion
of k currents costs at most (4+m)^k in total absolute multiplicity.
Every raw argument radius is at most its curvature radius+1 (for a
winding at most n). The raw endpoint-plus-argument length is at most
m+k. Hence at a smaller rate a'<a the absolute raw row and column norm
are bounded by
```
C = sup_{m≥0} (4+m)^k exp(a'k) exp(-(a-a')m) × (1+(m+k))/(1+m),
```
times the direct (119.2) bound. This is a finite number independent of
period and history. Fixed spin and color dimensions cost fixed factors.

Conversely expand each raw argument using the full signed incidence
list of section 2, keeping all occurrences before summing absolute
values. With raw length h, the number is at most
`[4(9(1+h)+1)^2]^k`. The new donor length is at most
`9h+10k` and its actual based-transport read length is bounded by a
fixed constant times one plus that length (choose the exact adopted
route radius before fixing the rate). At sufficiently smaller b>0
this polynomial is paid by exp(-(a'-9b)h), or the corresponding
stronger actual route-length constant. This proves the weighted
positive occurrence mass required by the native
`actualOldStationaryGeomMeasurePrice432`, provided its canonical
decoder is precisely this incidence roster (or an exact finite
equivalent with the same complete occurrence bound).
Row and column estimates follow separately, using the same first-root
length (the reflected column in (119.2)); no volume factor is introduced.

Crucial: the one-time loss is **not iterated** on the measured canonical
row. Maintain direct shadows J1,J2 by the original Lemma 119.1 chronology:
- At bare input both vanish. At degree1 separate the true inherited
  degree1 term and generated actual stationary graph with degree1 input
  set to zero. The former has the exact derivative of the graph map at
  zero and the true linear stationary curl response; its direct price is
  C_J,1 L^-1. The latter has the actual gauge-covariant H1 raw jet,
  Ward-null in gradients, and the uniform source bound of donor pp962--963.
  Take one axial expansion to construct its direct row, and add to the
  inherited direct row at fixed admitted rate a1.
- Measure H1 from this direct row by the exact leading raw derivative
  composition above. Apply the runtime canonical incidence once at a
  smaller rate b1; this is precisely the mathematical *same* leading
  degree1 raw tensor. Its nonlinear completion need not agree with the
  direct row away from first order. Keep the actual runtime degree1
  completion, including the full varying projection, in the degree2
  subtraction. Never substitute the direct degree1 nonlinear completion.
- At degree2 separate the true inherited degree2 linearized term. Its
  raw homogeneous tensor equals the direct fine shadow J2 by induction;
  higher terms of the degree2 canonical completion cannot affect this
  degree. Thus its transfer is exactly the direct inherited term with
  donor C_J,2 L^-3 contraction at fixed rate a2. The generated degree2
  term uses the actual canonical incoming and outgoing G1 completions.
  Their bounded one-fold b1 radii pay their differentiated transporters
  and varying projections at a smaller fixed rate. The actual residual
  vanishes through degree1; the donor's Ward argument applies to this
  *complete* residual, not individual paths. Construct its direct
  degree2 row from its actual raw Hessian and add to the inherited one.
  Then measure the raw H2 and price the adopted canonical incidence at
  a single smaller b2. Projection of degree2 at identity is already the
  matching block and adds no unaccounted lower term.
- At the next stage use the actual canonical runtime fields to evaluate
  G1 and G2 on the same repaired field. Direct shadows are only
  coefficient witnesses with identical leading raw jets. Their fixed
  rates a1,a2 satisfy the original contractions; b1,b2 are the fixed
  smaller prices for the runtime read, not new recursive shrinkages.

Under the original genuine stationary germ/blocked-gap and common
history assumptions of Lemma 119.1, this proves the finite original
candidate degree-row occurrence mass, with no assumed independent
physical mass gap. The exact native stationary tensor measurement
and canonical decoder adoption remain needed to apply this price to
the present effective runtime code. Same-law scalar/Used/fit and all
forced selected-label caps are separate.

## 4. Positive-support finite keeps (why arbitrary key types are not enough)

For the adopted finite roster, both stationary degree-key supports are
finite outright. The actual Fourier/Neumann/contour banks are still
countable; include all true lifts, finite physical intermediates, full
signed symmetry and repeated channel occurrences. At each finite depth
and fixed lattice, recursive finite keeps of finite primitive/graph
rosters, truncated power order and lifted finite boxes exhaust the
countable actual path tree. Preserve the base raw/flat and all region
isomorphisms: a finite keep is selected in the base roster and transported
before evaluating, not selected by the observed coefficient.

Even when a key type is arbitrary, a finite nonnegative chart-independent
envelope tsum implies at most countably many positive-envelope keys:
for each positive threshold 1/n only finitely many keys can exceed it.
The rest vanish in every same-roster chart. For finitely many physical
endpoints and colors, the envelope gives a common finite keep with
arbitrarily small omitted positive mass. This is not a proof that the
untracked canonical key has this envelope; sections 2--3 identify the
needed actual incidence proof. For convergence raw+flat absolute
envelopes may be used along fixed isomorphisms, but the sharp price of
their actual same-label signed difference (physical symmetric nine bank)
is retained independently for the occupied hit bound. No grade is claimed.

## 5. Reproduction

`check_graph_shadow.py`: PASS 5,412 rooted link identities, 435,921
ordered occurrences, 955 winding occurrences; exact rational ordered
quadratic replay. The test checks the integer-current identity modulo
the actual periodic sites for every case; it does not test equivalence
to the untracked imported native decoder.

`ActualCanonicalAxialOccurrenceRosterJan02.lean`: finite dependent
occurrence type and native numerical bank adapter candidate, with
an explicit original decoder equivalence receipt. Source only, strict
native compiler closure pending. This packet does not score U03/U04.
