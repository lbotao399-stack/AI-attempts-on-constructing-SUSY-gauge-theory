# Independent native-Dot review: unconditional ProductDensity

Operator Renko6626. Reviewer independently assigned native Dot, same model
family, not external human/cross-family review. Owner PR #1639 Step17→18,
supporting Issue #1655. Read project AGENTS conventions. No Codex, remote
writes, original proof changes, score changes or new unsupported science.

## Verdict

**PASS. Exact unrestricted ProductDensity from the previous joint-density
packet is now unconditionally proved in the actual 4.32 owner toolchain.**
The new receiver wrappers eliminate the former donor-density hypothesis.
This is a substantive closed analytical test-space gap; it does not create
the actual physical corrected simultaneous source hierarchy or supply its
uniform seminorm estimates and common limits. It is NOT a completed physical
Step17→18 or full SYM theorem.

Three new modules and two rebound prior Step16 modules compiled independently
in fresh isolated `replay-oleans`. Audit matched **every exact named
declaration**, 29 + 19 prior, 27 new, total 75; all used only
propext, Classical.choice, Quot.sound. No sorryAx or other user axiom.
Input SHA256SUMS (all 8 package entries) and previous joint-density lock
were checked. See `dependency-verification.log`, `independent-replay.log`,
`axiom-replay.log`, and rebound audit logs. Lean 4.32.0 / owner project with
Mathlib pin 81a5d257c8e410db227a6665ed08f64fea08e997.

## Exact dependency rebinding

Verified actual pinned main 81802336ff39a567901c59a19f42c37f84209a6f,
path n1/research/overlap_step16_lean_20261230/joint; extracted each source
directly from Git objects and compared to cached Step16 sources and author
rebound outputs. Original blobs:

- LatticeWeight 5480ee0551a356aa016c4fda62d4893bfd9b3c53
  (SHA256 2a5bb93c975df86bdb5116d9e8a12bca7e1d258ea87f6ab9e355c0beab43d4e4);
  the imported owner Step16Prep/LatticeWeight.lean is byte-identical.
- FourierCoefficients 167f93b9d2c03fa0d226df44f34ed198b41d166a
  (3fc94e974af75fa1a15f10917356e2e3ec08d13d0c7279a114b0e891beb556a6).
  The only changed bytes are the first import line, from LatticeWeight
  to Step16Prep.LatticeWeight. Verified all subsequent bytes identical
  by cmp and reproduced author's adapted SHA
  a35c52dc9acef3c1b7dec7341272818bc40d3711717e5cc15fd96f0dc09678cd.
  This avoids duplicate namespace declarations from two installed module
  identities, without changing any definition/proof body.
- TorusReconstruction b41b09ad59438e91c20073f6994c8cdfdefc7278
  (16be215c08e87401427dd57634ba7ffc6faca78b951efdf6dd33a5006df201c6)
  is byte-identical throughout original, local independent rebound and
  author rebound.

The old proven `cutoffFourier_uniform_jets` has exactly the finite-depth
regularity, compact support, strict open unit cell, inner margin, and
all derivative orders <=m needed here. It obtains actual reconstruction
by torus character expansion with reciprocal analysis/synthesis phases;
uniform jet convergence follows coefficient weighted summability and
smooth-series differentiation theorem. Its output is genuine uniform
convergence of iterated Fréchet derivatives of finite Fourier sums over
Finset directed atTop. `cutoffMode_position_factor` uses exact
finProdFinEquiv and product over all coordinates, not a source covariance
or density hypothesis. Rebound source copies are ephemeral local
dependencies, not new submitted files; archive should keep only the
manifest, proofs, review and logs, not generated copies / .oleans.
Prior Step16 attribution retained.

## Mathematical audit

### FlatFourierDensity

Actual modeTest is globally smooth Schwartz because the product cutoff
is compact and the character smooth at every order. The closed-cube
topological support proof uses vanishing outside and closure containment,
not weak pointwise approximation. For each finite Fourier sum error the
support is in one **fixed** closedCube (independent of truncation indices):
the cutoff annihilates outside and target's support lies within its open
cube. Hence every Fréchet derivative of the error vanishes outside via
support_iteratedFDeriv_subset. The sum is represented by the actual finite
Schwartz sum of exact cubeCoeff times modeTest. For (weight r, derivative m)
the proof chooses compact norm bound B and W=max(1,B)>0 and
eta=epsilon/(2 W^r); invokes uniform jet convergence at order m and
Schwartz source's adequate smoothness m+d+2. On the common closed cube,
||x||^r <=W^r, so each weighted derivative <= epsilon/2 by the triangle
difference of iterated derivatives. Outside, derivative=0.
The Mathlib Schwartz seminorm basis yields convergence atTop in the
**actual** Schwartz topology. No requirement that all seminorms use the
same tolerance/rank, no derivative control postulated independently of
prior theorem, and no forbidden assumption that uniform derivative
convergence on whole Euclidean space by itself implies weighted topology.

### PhysicalDensity

Owner actual Paper.Space=EuclideanSpace ℝ (Fin 4) and
Configuration k=Fin k→Paper.Space. Mathlib finProdFinEquiv(μ,j)
has index j + k μ, as confirmed in pinned Mathlib Logic/Equiv/Fin/Basic.
The proof's scaledFlatLinear and scaledPointLinear use exactly that
ordering. Inverse uses WithLp.toLp 2 of s^-1 times same coordinate,
both inverses, add and scalar laws checked. Finite-dimensional continuous
linear equivalence is used, not a falsely assumed isometry.
For compact original f let B bound ||x|| on tsupport f and set
s=1/(4(|B|+1))>0. Each Cartesian coordinate is at most ||x_j|| <=||x|| <=B
for support points, using exact PiLp norm-coordinate and pi norm bound.
If support empty no point is required and |B| handles arbitrary B
without division by zero. Topological support of pullback by e_s^-1
maps into original tsupport, so each flattened coordinate |y_q|<=1/4
(in fact strict when B finite) and belongs to (-1/2,1/2).
This also supplies exact inner margin δ=1/4 wherever the test is nonzero,
sufficient for cutoff unity; no wrap or translated boundary survives.
Compact support pulls back through homeomorphism.

For each n, pulling flat mode back by e_s gives product of actual
one-point mode functions pulled back through the *same* s and per-point
scaledPoint. Their supports compact via homeomorphism, each is Schwartz
and evaluation identity follows exact positionBlock and factorization.
Coefficients n are arbitrary full 4k integer arrays, including repeated
frequencies; the product of block modes uses every physical coordinate
exactly once. Pull the finite sums back via a continuous complex
Schwartz CLM; it maps g=f∘e_s^-1 to f by inverse identity. It maps every
finite sum into the literal Submodule.span of the prior ProductSet k.
Closedness of closure and actual full topology convergence finish
compact arbitrary joint tests. No product density used in this argument.

k=0 is handled independently rather than invoking dimension-positive
Fourier result: Configuration 0 singleton, emptyTest=1 belongs to
ProductSet 0, f=(f 0)•emptyTest. Arbitrary noncompact joint Schwartz f
uses verified `compactCutoff_tendsto` in actual full Schwartz topology
and compactness of each approximant. Closure of span contains each
approximant and hence f. `productDensity : ProductDensity` is the **same**
namespace/definition as previous joint-density, literally no hD input.

### Consumers and remaining physical inputs

`hierarchyTranslation` and `jointPSD` directly apply the earlier
verified proofs using unconditional productDensity. Real-displacement
covariance is still an actual canonical S product-word premise; product
PSD for same S still premise in generic transfer. `corrected_jointPSD`
uses original canonical PSD (S), actual common finite scalar record
TwoStageScalarLimits grade D (wordEval S) (wordEval S'), finite D diagonal
and reflection. It derives corrected full S' joint PSD, no independent
corrected product PSD, corrected joint PSD or density assumption.
This does **not** eliminate old S PSD; it assumes already-defined continuous
joint Hierarchy S/S' and physical source identification, no construction
from arbitrary product coefficients. The density proof is not an
unconditional kernel-extension theorem from product seminorm bounds
alone. Actual full marked/contact covariance, physical uniform D/Z bounds,
common selected cutoff→volume limits and physical S/S' realization
remain. Earlier 4.19 donor SchwartzKernel.exists_kernel proof still
not imported into 4.32; only its unrestricted density purpose has been
replaced by an independent already-available Fourier route. No separate
unrestricted/strict-half density gap remains in the same proof chain.

## Independent exact regressions

`check_density_scaling.py` uses exact Fraction arithmetic, direct
finProdFinEquiv formula, independent finite product amplitude and rational
phase argument modulo 1 (captures e^{2πi phase} equality without float).
Bump is a pointwise polynomial surrogate for cutoff plateau; it is not
the actual smoothTransition function and offers no smoothness proof.
Counts in scaling-regression.log: 1,365 scaled inverse/support cases
(including rank0), 8,190 coordinate blocks, 2,730 amplitude and phase
factorizations, 1,260 product cutoff outside-support zeros, 2,970
weighted-jet finite checks. Six explicit mutants fail: row-major layout,
wrong inverse scale, omit scale, omit weight compensation, derivative tail
escaping common support, wrong synthesis frequency sign. Boundary
values and empty products also checked. These check finite algebra and
scope, not Fourier convergence, which is Lean-verified above.
