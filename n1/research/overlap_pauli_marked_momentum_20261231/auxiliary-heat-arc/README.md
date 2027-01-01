# Actual infinitesimal regular-source heat mark (one Pauli fine-link direction)

## Result and exact boundary

The prior independently reviewed `auxiliary-heat-mark` packet established
the actual finite group difference bound in the two rooted legs of the
native heat excitation coefficients, with no volume factor. This
packet proves the corresponding *derivative exists* and that the
same quantitative bound passes to that derivative. It does not infer
differentiability from the previous Lipschitz estimate.

Use the literal first fine constituent of the original hard-two
fermion transporter, on the actual doubled fine gauge field U and same
physical AP chart. A nonzero original WilsonWeight at U is assumed.
The path is precisely the owner's Pauli subgroup convention,
`exp(i t sigma_a) = cos(t) I + i sin(t) sigma_a`. It multiplies that one
selected fine link on the left. Its exact adjoint derivative at t=0
is `ad(i sigma_a)`, of operator norm **2**, not 1. It is the
Pauli-generator coordinate, not an assumed half-angle coordinate.

For each original native heat excitation tensor (creator and
adjoint-ordered remover), write F(t) for its exact reindexed values on
that path. Let R be the anchored two-leg cost of the reviewed prior
packet. Then for every u≥0,
 
  R(F'(0)) ≤ 16 HMarkConstant tensorMarkCost(u).

Here tensorMarkCost(u) is exactly the prior proved explicit scalar
factor

  12 [Prefactor*(2u localCost² AbsDiffCost) + PiDiffCost*localCost]
       exp(-u/2).

All fixed constants are independent of the lattice volume. In the
actual scaled single-coordinate path t ↦ exp(i r t sigma_a), the
derivative is exactly r•F'(0); its rooted norm costs |r| times this
bound. This covers a known scalar normalization or one given direction
weight, not simultaneous many-link or mixed derivatives.

## Modules

1. **ActualSU2MarkArc.lean**: prove that the exact cos/sin matrix
   is in SU2, is continuous with identity base, has the literal
   entry derivative i sigma_a; use the owner's actual adjoint
   derivative at identity to obtain the matrix derivative ad(i sigma_a).
   The finite matrix-coordinate derivative is verified in the same
   operator-norm structure.
2. **ActualMarkedHDerivative.lean**: prove the exact left color
   derivative ad(i sigma_a) Adj(U_e) and the physical hopping slope
   with its AP seam, forward/backward hop adjoints, and gamma and
   chirality matrices. Bind the selected first fine-link path via
   the previously proved hard-two link update identity. This gives
   HasDerivAt of the actual linked H, even before imposing regularity.
3. **ActualHeatFunctionalSmooth.lean**: obtain differentiability of
   the *actual* owner sign coefficient series from a real
   FormalMultilinearSeries of radius ≥1, using the original coefficient
   norm bound. Compose with the polynomial slack 1−H²/256 at any
   point where its norm is <1. Obtain actual polarity, projector,
   H*polarity, exp(-2u|H|), and both projected tensors' differentiability.
   Literal H-level formulas are definally the same source tensors
   reindexed in the previous packet. No eigenvector differentiability
   or global spectral gap is assumed.
4. **ActualNativeHeatArcDerivative.lean**: exact native reindex and
   analytical derivative existence at a regular base from the original
   Weight regularity theorem. Its nonzero original WilsonWeight
   remains nonzero along the actual continuous fine arc locally
   (only local regularity, already proved). Use punctured
   difference-quotient convergence of both actual physical tensors
   and their adjoint group direction, continuity of R, and the reviewed
   literal group bound. The final theorem
   `actual_native_heat_arc_derivatives` supplies both HasDerivAt
   and the rooted derivative bound, for one actual Pauli direction.
5. **PauliDirectionNorm.lean**: exact three ad matrices, their
   Gram diagonal with two eigenvalues 4 and one zero, and operator
   norm 2; the fixed representation normalization is not abstract.
6. **NormalizedHeatArcMark.lean**: exact real rescaling of the
   actual coordinate and its rooted derivative, with |r| cost and
   the explicit factor 16. This retains the same physical path,
   not an independently prescribed coefficient kernel.

## Next first genuine physical gap, not solved here

The actual Heat §2 and rotation §2 require an off-support coefficient
extension for arbitrary fine link arrays, through six real coordinate
derivatives with connected length and derivative-direction moments.
The source's specific construction groups complete site blocks of the
actual slack power T^k first, with HS norm ≤sqrt(12) q^k on support
(q=511/512), applies one smooth radial truncation equal to identity
there and globally bounded by 2sqrt(12) q^k, then forms replacement
powers for n=jk+r. It chooses k and a small positive connected rate so
both endpoint sums are ≤q0^k for q<q0<q1<1. At most six grouped blocks
are marked, with fixed derivative costs; polynomial n^6 is absorbed
into q1^n. One must preserve all read regions through that operation
and direction weights in the chart (Heat §3 uses t(1+d(o,e))²).
The present first, one-link, open-support derivative supplies a useful
actual local ingredient but neither provides that unrestricted radial
extension nor its six arbitrary-link derivative estimates. It also
does not differentiate the extracted scalar heat factor, fit the
physical mass/occupied comparison, control repair/flag histories, prove
the normalized marked quotients of Step05, or establish Step18/19.

The latest owner reduction note, Step18 in
`paper/reviews/step08-14-18-reductions-dec30.md` at owner head
b28074f4b86e95f47f00c28cc11098f62223bd4d explicitly locates the
remaining same-law analytic supplier in Step05 marked comparison.
No score change or whole-step closure is claimed.

## Exact sources and checks

Original owner pin b7035a5e2169aeff0c66d78e148f1031c4b34e64;
latest locally fetched owner head b28074f4b86e95f47f00c28cc11098f62223bd4d.
The relevant Smooth/Vary/Step01/Step02/Functional/Wilson/Symmetry files
are byte-identical at these two pinned heads (proof body of cached
Step01 exact, narrowed imports only, as in its previous replay).
The source main was 0644642e10afbfbc3145229cf53be3e59d49939b at start,
checked through b3649010169620f46e24fd8449670f902ea6cc95 (#2123/#2126;
new corrected Euler finite-gauge integration is distinct). Physical
Heat/rotation/lifts exact blobs verified by provenance.py.
Lean4.32, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997. No umbrella
build or changes to the reviewed 11-module prior endpoint packet.
 
The strict replay script compiles each exact new module in its own
temporary import path, `--trust=0 -DwarningAsError=true -j1`.
The separate Sympy exact diagnostics test 6 SU2 circle
unitarity/determinant equalities, 6 matrix direction/Gram checks,
12 left-color derivatives and 96 actual local Wilson slope cases.
They kill six deliberate mutations: half-angle and reversed generator,
right instead of left multiplication, missing AP seam sign, backward
marked hop, and wrong Wilson gamma sign. They are finite diagnostics,
not replacements for the analytic Lean proof.
