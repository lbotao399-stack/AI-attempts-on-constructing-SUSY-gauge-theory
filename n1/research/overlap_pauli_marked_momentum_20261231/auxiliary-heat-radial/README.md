# Actual Heat §2 grouped radial extension: closed support + arbitrary arrays

**What this proves.** A literal smooth radial truncation of the
actual 12×12 physical site blocks of the original Wilson slack power
T^k (T = 1-H²/256); not a chosen abstract kernel. On the original
closed support it is exactly the original grouped power, and everywhere
on arbitrary SU2 link arrays it has the source HS envelope. The
reconstructed whole matrix has a global real C∞ ambient matrix-coordinate
extension. A fixed group length and strictly positive site-endpoint
weight give both uniform weighted block row and column contraction.
The actual replacement of every power n=jk+r has a uniform geometric
q1^n block row+column envelope and is exactly T^n on closed support.

No global spectral gap is used or assumed. No full C^6 quantitative
derivative/read-moment estimate or mass-fit/flag/RG comparison is
claimed.

## Source and exact definitions

Use Heat §2 and rotation §2, whose specified q=511/512, inner
HS radius sqrt(12) q^k and outer radius 2 sqrt(12) q^k enter
these exact Lean definitions:

  innerRadiusSq(k) = 12 q^(2k)
  chi(B) = 1 - Real.smoothTransition((HSsq(B)-r²)/(3r²))
  radialTrunc(B) = chi(B) • B

Here the cutoff parameter r² is the SQUARED inner radius. The
smoothTransition plateau of zero is for argument ≤0 (so the
identity includes the inner boundary); its plateau of one is
for argument ≥1 (so the truncation is exactly zero from 4r²).
This is real C∞, **not analytic**: Lean4.32's ContDiff ∞ differs
from the analytic parameter ⊤.

### ActualSiteBlocksHS

The physical fiber is Fin4 × Fin3 (spin and adjoint color).
The site block is literally A[(x,p),(y,q)]. Reassembly is
inverse to extraction; product of full operators induces the
exact site sum over products of physical blocks, not an
independent new carrier. The explicitly defined HS norm is
Mathlib's Frobenius norm on the fixed 12×12 blocks, and obeys
triangle, submultiplicativity, adjoint and scalar rules. In the
FULL physical matrix's L² operator norm,

  HSsq(block(A,x,y)) ≤ 12 ||A||op².

This is proved by the actual twelve column vectors, using
the full operator bound on each unit coordinate vector and
then restricting to site x. It is not a 144-entry bound and
does not charge full-lattice Frobenius norm.

### ActualRadialBlock

Proves exact plateau and cutoff boundary identities, global
HSsq ≤4r² and HS≤2sqrt(r²), preservation under star,
and real C∞ smoothness of the explicit finite polynomial
HSsq and smoothTransition-based truncation. The cutoff
operates on the complete grouped block after its paths have
been summed, not independently on entries or paths.

### ActualGroupedSlack

The literal grouped block uses T(U)^k = slack(actualH cut U)^k.
For every actual coarse Regular field (weak plaquette inequality,
including equality), the HS bound above and actual Safe.good
show chi=1. For the original fine WilsonWeight, closure of its
nonzero locus lies inside Regular composed with fermionLinks
because the owner Regular is closed, its actual link map is
continuous, and its actual Weight regular theorem applies on
the nonzero locus. Consequently the identity is proved on
the true CLOSED fine support, not just strictly admitted fields.

On EVERY SU2 array the clipped block has HS≤2sqrt(12)q^k.
The original strict finite propagation of H survives the power
and clipping: no nonzero block beyond distance 2k. Exact
unrestricted local read dependence is supplied by Strict.localU
and original Wilson frame. Each recorded block read region is the
union of its two endpoint balls of radius 2k+2. The fine read
set retains BOTH actual constituents of every hard-two coarse
transporter wholly in that region; agreement on that explicit
finite set proves equality of the grouped physical block. The
read region is deliberately retained even when a coefficient
clips to zero. Original H is selfadjoint unconditionally on
SU2 arrays, and radial star invariance preserves Hermiticity.

### ActualRawGroupedSmooth

A concrete ambient RawGauge array consists of actual fundamental
2×2 complex matrices as real coordinates. The raw adjoint uses
the exact owner's trace polynomial with star, the hopping exact
seam/color/spin formula, and raw H the actual original Wilson
stencil. For SU2 arrays, these agree definitionally with the
owner H. Real finite coordinate maps, finite sums and products
give raw H real C∞, hence raw slack powers and the actual radial
grouping C∞. This proves global smoothness of the SAME reassembled
physical coefficient extension, even for arbitrary ambient raw
matrix arrays; every raw clipped block still has the HS envelope.
Smoothness existence does not by itself prove uniform derivative
norm bounds as the ambient number of variables increases. The
unclipped H/remainder bound below is only for actual SU2 arrays,
not for unbounded ambient raw matrices.

### ActualSiteBlockRows

The endpoint weights are exp(s * actual torus site distance).
Site-ball cardinal is exactly bounded by (2r+1)^4 using actual
periodic lifts, without counting spin/color a second time.
Both block row and column budgets multiply using literal siteBlock_mul
and HS algebra. The identity site matrix has HS cost sqrt(12),
not one. Each grouped block on any array therefore has row and
column cost at most

  (4k+1)^4 * 2sqrt(12) q^k * exp(2ks).

This is the **site-endpoint weighted** part of the source
connected estimate. Complete read regions are recorded above;
this row bound does not charge an additional connected-tree or
all-read-direction polynomial moment.

### ActualGroupedPowerBudget

The exact polynomial times geometric q/q0 summability shows there
exists a positive fixed k with
2sqrt(12)(4k+1)^4 q^k < q0^k for q<q0<q1<1. Choose explicit
s = log(q1/q0)/2 >0, then the weighted grouped contraction is
≤q1^k<1 in both endpoint directions, uniformly N and every SU2
array. Source read-size/length moments may require further
reduction of this positive rate; they are not claimed by the
endpoint result.

The original donor frame proves ||H||≤13 without a gap hypothesis.
Consequently the ordinary slack has norm ≤2 on all SU2 arrays,
so each fixed fewer-than-k remainder power has a uniform finite
HS endpoint cost from exact propagation and actual site count.
Define the replacement of every original power by

  (clippedSlackPower k)^(n/k) * T^(n%k)

in that order, without commuting grouped and ungrouped factors.
On the closed physical support it equals T^n exactly, by the
already proved clipping identity and natural division algorithm.
On arbitrary SU2 arrays the actual matrix has both endpoint budgets
≤ replacedCost(s,q1,k) * q1^n, with explicit fixed
remainderCost and sqrt(12) identity factor and q1^(-k) prefactor.
No unproved globally small unclipped slack norm and no factor
depending on lattice volume enter.

## Remaining physical obligations

These results close the actual grouped radial-extension,
closed-support identity, ambient C∞ existence and zero-mark
geometric **endpoint** envelope. They do not give the uniform
six-real-derivative estimate. The next concrete ingredient
is a fixed-k first marked-block quantitative derivative on
all SU2 arrays: prove the derivative operator norm of this exact
radial map bounded on the fixed-dimensional actual block range
(or all blocks by its compact support), use unconditional original
H≤13 and previous actual fine-link H displacement bound, differentiate
the same actual grouped H power, then transport the cost and the
exact read-set mark test. This would not yet close six mixed
marks, arbitrary simultaneous chart directions or connected
length/direction moments; those require a separate quantitative
construction. Global gauge and other full kernel symmetrizations,
the actual coefficient-series (sign/square root/heat) lift on this
extension, derivative estimates of those series and the source's
heat/mass-fit/flag/repair integrated comparison also remain separate.
There is no new Step05/18 closure or score claim.

## Exact provenance and checks

Owner original b7035a5e2169aeff0c66d78e148f1031c4b34e64;
latest fetched owner 80c3aceb7149061e117278363512257c700404e8
(T=8 unchanged; relevant Step02/Functional/Wilson/Symmetry files
byte-identical). Main started 2e325b417dc0ca6f56edf94f385a1dd475cb23a4
(#2127/#2128/#2129); latest 9676ab8d92e571082e6e3808523389426090609a
(#2132 adopted previous rooted source heat and OS spectrum packets).
This new grouped extension is distinct and was NOT in that adopted
PR. Existing MagneticFine "radial" files address free symbols and
finite-gap error propagation, not this off-support radial truncation.

Lean4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997,
exact donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0.
The provenance verifier checks exact owner/donor/formal source
blobs and independently reviewed prior boundary/local-heat/mark
source manifests. No remote writes, umbrella build, or changes
to those locks.

The replay script compiles these six new modules in a separate
temporary module root with --trust=0 -DwarningAsError=true -j1.
The separate exact rational diagnostics check 40 HS block product
inequalities, 27 plateau/envelope cases, 7,832 literal fine read-set
cases, 20 site-ball counts, and a conservative explicit example
of admissible grouping length (k=65536 at q0=1023/1024, using
2sqrt(12)<7). The transition-strip diagnostics sample algebraic
factors in [0,1]; they do NOT pretend to evaluate a nonrational
smoothTransition at arbitrary rational arguments. Six mutations
are killed (path-wise/entry-wise clipping, omitted closed plateau
boundary, forgotten twelve-column normalization, omitted second
fine constituent, reversed grouped/remainder order).
