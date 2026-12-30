# Actual doubled fine Wilson–Haar boundary and hard-two midpoint color supply

Native local Lean 4.32 research contribution under Yunbo Sun (Renko6626);
Issue #1655 / owner formalization PR #1639. Direct finite geometry and
measure sublayer of the actual Step18 proposal, not a new abstract Gram
hypothesis. No Codex, remote write, owner file edit, ledger score or
claim of complete Step18.

## Source identity and non-overlap

Owner PR #1639 head b7035a5e2169aeff0c66d78e148f1031c4b34e64,
paper/main.tex blob 718cb8c4d8085a386eaae6eb8b9ccf0444e92845.
The packet imports the compiled owner `Paper.Target` directly.
Exact `formal/overlay/Paper/{Functional,Step02,Haar}.lean` byte
identity is checked by provenance.py. Cached `Paper/Target.lean`
differs from that owner head by exactly one doc-comment clarification
about the auxiliary-Gaussian `6` subtraction; the full declarations
are identical. No owner code or old native operator source was copied
into these new proof modules. Lean 4.32.0, cached Mathlib
81a5d257c8e410db227a6665ed08f64fea08e997.

Latest inspected main e6fcc9447fba0cee857f2867d992d46d0c959f77.
The two preceding proposals #2095 and #2098 and the later #2101
`native_referee_physical_packet106_20261230/PR1639-b7035a5e-actual-Step18-inserted-half-word-comparison-and-diagonal-limits-dec30.md`
(blob 7cf9ea12965893ad567a26ca984cd55630f40892) specify precisely this
fine odd-root, common shared boundary G, Wilson/collar/Haar split into
W0(G) W+(x,G) W+(y,G), and varying midpoint transporter story.
Packet106 `ActualHeatMidpoint432.lean` and
`ActualPhysicalThetaPhase432.lean` establish the abstract complex
cross-generator and physical phase, respectively; neither supplies
the literal doubled-link topology, probability Haar decomposition or
physical color assignment proved here. No duplicate abstract matrix
Gram or physical phase proof. Exact note and module blobs are verified
as context by provenance.py. The separately locked native operator
packet auxiliary-midpoint realizes the actual finite CAR/whole-flow
positive algebra; the present proofs do not import or duplicate it.

## Exact Lean results

All new declarations are in `Step18Aux.Boundary`. They are expressed
in the literal owner `Paper.GaugeField (N*2)`, `Paper.plaquette`,
`Paper.wilsonWeight`, `Paper.IsCutoff`, `Paper.haar`,
`Paper.gaugeMeasure`, `Paper.fineSite`, `Paper.fermionLinks`,
`Paper.adjoint` and `Paper.fieldStrength` data. Not a coarse
effective Wilson replacement, gauge fixed crossing model, or abstract
kernel with assumed factorization.

1. **FineBoundaryTopology.lean:** all N : ℕ+, any four-vector axis.
   Fine side length 2N, shared plane times 0 and N. Only the tangential
   fine links on those two slices are boundary links. Each normal
   positive-direction link is assigned by its starting time to exactly
   one half. Every other tangential link belongs to one half.
   `faceLinks_allowed` checks every elementary fine plaquette with
   distinct directions, including wrap, is contained in exactly one
   closed half or solely in the boundary. `plaquette_agree` proves its
   literal value independent of other half. This would be false for
   an unsplit coarse path crossing a plane; it is the fine one-hop
   plaquette geometry that works.

2. **FineWilsonFactor.lean:** `wilson_factor` exact product split
   into disjoint B/P/M indexed plaquette sets (no boundary double
   counting). `slabWeight_agree` proves each factor depends only on
   its named closed slab. Boundary and half factors nonnegative if
   the original cutoff is nonnegative, continuous if `IsCutoff c`.
   Real trace cutoff and Wilson plaquette factor invariant under
   inversion and noncommuting SU(2) conjugation. No positive-type
   hypothesis on the collar or artificial cutoff smoothing.

3. **FineHaarSplit.lean:** actual nested subtypes of owner fine links,
   measurable equiv `boundarySplit` and exact measure-preserving
   product split. `merge` is its inverse, each of B/P/M projections
   exact. `integral_boundarySplit` ordinary Bochner/Fubini identity,
   with displayed integrability. `W0,Wplus,Wminus` are the literal
   slab weight with irrelevant coordinates arbitrarily completed by
   identity links; geometric independence theorem ensures no actual
   configuration is gauge fixed or discarded. `weight_merge` and
   `integral_weight_split` use original unnormalized weight and
   original normalized product Haar, not separate fit normalization.

4. **FineReflection.lean**, **FineReflectionWeight.lean:** actual
   site reflection t ↦ −t mod 2N. A normal positive-root link at t
   maps to root −t−1 and is inverted, tangential link just reindexed.
   Reflection involutive, permutes slabs and fixes boundary pointwise.
   Tangential plaquette reflects literally; two possible normal
   orientations are conjugate inverse of the reflected plaquette,
   retaining full noncommutative order. `slabWeight_reflect` uses
   exact whole-index permutation and physical trace/collar invariance.

5. **ReflectedFineHaar.lean:** `normalized_left_unique` uses compact
   nonabelian Haar uniqueness to show that normalized left-invariant
   probability on the actual SU(2) equals owner Haar. First derive
   right invariance by normalized right translates, then inverse
   map is normalized left invariant. No commutative-group Haar
   inversion instance assumed. `reflectHalf_preserving` is the
   product normalized Haar-preserving actual half-link bijection and
   inversion. `reflect_merge` swaps two independent positive-half
   configurations at the same fixed boundary, exactly. 
   `wilson_reflected_factor` and
   `integral_reflected_split` are the final literal finite formula:
   
   U(G,x,y) = merge G x (reflectHalf y),
   
   wilsonWeight(U(G,x,y)) = W0(G) Wplus(G,x) Wplus(G,y),

   ∫_U wilsonWeight(U) f(U) d gaugeMeasure
   = ∫_G ∫_x ∫_y W0(G) Wplus(G,x) Wplus(G,y) f(U(G,x,y))
           d pHaar(y) d pHaar(x) d bHaar(G).

   For any complex f with actual weighted integrability, β:ℝ and
   original `IsCutoff c`. G is integrated exactly once, not a
   disintegration on a guessed measure-zero boundary.

6. **FineCoarseCrossing.lean:** actual odd root fineSite val = 2x+1
   in each direction. Internal plane crossing when 2x_axis+2=N;
   periodic cut when x_axis+1=N; exactly two opposite half-links.
   Actual elementary fieldStrength at strict interior coarse sites is
   local to that closed slab. `fermion_cross_color` proves generic
   literal hard-two link's adjoint transport equals
   Σ_c forwardColor(i,c) star(backwardColor(j,c)), where each is
   the actual adjoint transporter along one half-link, right link
   inverted, not an assumed coefficient matrix. Both internal and
   wrap local dependence proved for the two factors.

7. **MidpointColorBinding.lean:** no arbitrary x/y color vectors left
   at the crossing. At each cut, the two literal links reflect to one
   another and their actual values on U(G,x,y) are x(p) and y(p)^−1
   (opposite order at the periodic cut). In the internal case
   `actual_midplane_cross_gram` is
   adj(Ucoarse)_ij = Σ_c A_x(i,c) conj(A_y(j,c)),
   where A_x,A_y are the SAME physical row function of the independent
   positive half gauge x,y at the same shared midpoint color index.
   In the periodic case `actual_wrap_cross_gram` is
   adj(Ucoarse)_ij = Σ_c conj(B_y(c,i)) B_x(c,j),
   same physical column function, correct opposite orientation.
   There is no identity-crossing assumption and no independent
   summation over the shared color. This remains exact for N all
   positive when the crossing condition is met; the internal
   midpoint condition implies N even. It does not claim the
   physical odd-root support chart on unmatched odd-N cut positions.

## What remains (not a proof of finite physical auxiliary RP as a whole)

This closes the actual unnormalized fine gauge-factor and Haar
boundary step, and the coarse COLOR transporter part of the actual
cross generator. It does not prove that all Wilson-adapted spin
blocks, AP seam signs, charge-conjugation reflection and complete
inserted physical word action have been mapped to the same native
occupation/Klein bases of the operator-heat receiver. The current
#2101 phase and other actual adapters are explicit upstream work;
they are not assumed or asserted here. In particular, the physical
spin projector directions, both literal cross generator blocks with
all physical coefficients, full ordered centered/contact products,
forbidden support overlap and shared RG histories need their
actual common-boundary adapter. The auxiliary heat/mass comparison
and scalar normalization/selected continuum sequence are separate
Steps05/14/15/16 source suppliers. No conclusion on physical
normalized reflected positivity or Step18/19 full correctness follows
from these gauge and color identities alone. The geometry is
unconditional, while invoking the inserted half-word construction
requires the documented strict half support. The claimed fine
weight factorization is not claimed for the effective coarse gauge
measure or an arbitrary reflection plane crossing fine plaquettes.

## Exact diagnostics and replay

`check_boundary.py` does exact integer cyclic-root and Hurwitz
unit quaternion (actual SU(2) elements) arithmetic, no FP or fitted
matrix entries. Exhaust all fine roots and directions at N=1,2,3,4;
complete normal times and several tangent profiles at N=6. 92,928
link checks, 278,784 directed plaquette checks, 5,600 odd-root
crossing checks, 8 complete trace product multiset checks,
1,152 exact color matrix checks over pairwise 24 unit choices.
Eight killed mutations: omit normal root shift/inversion/conjugation,
omit second boundary, duplicate boundary factor, use reverse
transporter without adjoint, substitute same half transporter,
swap periodic cross order. These are scoped finite adversarial
diagnostics, not a substitute for general Lean or actual continuum
comparison bounds.

`replay.sh` verifies SOURCE_SHA256SUMS and owner provenance, copies
only these eight modules into a fresh temp directory, replays with
trust=0, warnings-as-errors and j1 against the already built exact
owner project. All 57 named audits are distinct and require only
propext, Classical.choice, Quot.sound (or no axioms). No hidden
sorry/axiom, no new large build. Disk free guard 850,000 KiB.
