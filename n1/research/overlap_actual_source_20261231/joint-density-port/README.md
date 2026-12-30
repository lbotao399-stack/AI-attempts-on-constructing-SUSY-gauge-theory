# Actual density of physical joint Schwartz products, using verified Step16 Fourier reconstruction

Operator Renko6626; native Dot subagent. No Codex, no remote writes, no score
change. Owner #1639 Step17→18, adjoint-overlap route. This packet discharges
exactly the unrestricted `ProductDensity` input of the previously locked
`joint-density` packet in the same owner Lean 4.32.0 environment. It does
**not** port the 4.19 SchwartzKernel donor: we reuse the earlier, already
verified Step16 compact torus Fourier construction instead. No big dependency
build was started, disk remained approximately 1.6 GB free.

## Exact proof result

`Step17Prep.JointDensity.Port.productDensity : Step17Prep.JointDensity.ProductDensity`
is an unconditional theorem. Recall the latter is precisely the density in
joint Schwartz space `𝓢(Fin k → Paper.Space, ℂ)` of the complex span of ordinary
products `P(x)=∏j f_j(x_j)` with each one-point factor a genuine compactly
supported Schwartz function. Physical `Paper.Space = EuclideanSpace ℝ (Fin 4)`.

- `FlatFourierDensity.lean` first strengthens the prior Step16 theorem
  `Step16Joint.cutoffFourier_uniform_jets` to actual Schwartz convergence.
  Given a compact flat test supported strictly in a unit cube with a positive
  cutoff margin, each verified Fourier mode is a compactly supported smooth
  Schwartz function. The partial sums are the literal finite sum of source
  coefficients times these modes. Every partial-sum error has its topological
  support in **one fixed closed cube**. Thus for every Schwartz seminorm
  (weight r, derivative m), the actual derivative difference outside that
  cube is zero by the support theorem for iterated derivatives; on the cube
  the weight `‖x‖^r≤W^r`, `W=max(1,B)` with B the compact norm bound. Applying
  the existing uniform jet convergence at tolerance `ε/(2 W^r)` yields
  weighted seminorm ≤ ε/2. The proof uses the canonical Schwartz topology,
  not pointwise convergence, and applies to every r,m.
- `PhysicalDensity.lean` uses the explicit scaled flattening LE/CLE

      e_s(x)_{finProdFinEquiv(μ,j)} = s (x_j)_μ,
      e_s^{-1}(y)_j = toLp_{2}(μ ↦ s⁻¹ y_{finProdFinEquiv(μ,j)}).

  Both inverse identities and real linearity are proved. For an arbitrary
  compact joint profile, choose B bounding the original compact support in
  the physical configuration norm and `s=(4(|B|+1))⁻¹>0`. Compose the original
  test with e_s⁻¹. Its topological support is confined coordinatewise to
  `[-1/4,1/4]`, hence the open `(-1/2,1/2)` unit cell with cutoff margin δ=1/4.
  This uses the actual inverse continuous map and physical coordinate norm
  inequality; no assumption that Euclidean and sup norms are isometric.
  The prior `cutoffMode_position_factor` then gives the same 4D block product
  on pulling each mode back by the exact e_s. Each one-point factor is a
  compact Schwartz pullback by its own scaled four-coordinate CLE. The
  finite transported sum lies in the span of precisely `ProductSet k` of the
  earlier canonical packet; the continuous pullback maps its actual Schwartz
  limit back to the original test. For k=0, every test is a scalar multiple
  of the genuine empty product (`emptyTest`). Finally the previous actual
  `compactCutoff_tendsto` proves general Schwartz density as the closed span
  contains all compact tests. No product-density or kernel theorem premise
  remains in this proof.
- `DensityConsumers.lean` supplies this actual theorem to the previous
  checked strict-half-support preserving density construction and
  `jointPSD_of_product`/`hierarchyTranslation_of_product`.
  `hierarchyTranslation` transfers real-displacement product covariance of
  the SAME existing S to its full `HierarchyTranslationInvariant S`.
  `jointPSD` transfers PSD of the actual S product kernel to arbitrary joint
  strict-half tests. `corrected_jointPSD` is the composite actual finite
  scalar law receiver (original canonical PSD, shared `TwoStageScalarLimits`,
  finite physical D diagonal/reflection). The density hypothesis, arbitrary
  joint PSD premise and separate product PSD hypothesis have all disappeared
  in that final theorem. This uses the already verified actual product
  correction, and the same S' canonical corrected hierarchy.

## Pinned prior Fourier source and import rebinding

The project prior Step16 research packet `n1/research/overlap_step16_lean_20261230/`
was prepared at local commit `46103d5389b0afd78b05cd80e933bed4826d0b72` with
integration base `d31845c95644d3143f52ba68a8ed8c4b11900499`; its exact source
blobs were verified in main `81802336ff39a567901c59a19f42c37f84209a6f`:

| prior source | Git blob | SHA256 |
|---|---|---|
| joint/LatticeWeight.lean | `5480ee0551a356aa016c4fda62d4893bfd9b3c53` | `2a5bb93c975df86bdb5116d9e8a12bca7e1d258ea87f6ab9e355c0beab43d4e4` |
| joint/FourierCoefficients.lean | `167f93b9d2c03fa0d226df44f34ed198b41d166a` | `3fc94e974af75fa1a15f10917356e2e3ec08d13d0c7279a114b0e891beb556a6` |
| joint/TorusReconstruction.lean | `b41b09ad59438e91c20073f6994c8cdfdefc7278` | `16be215c08e87401427dd57634ba7ffc6faca78b951efdf6dd33a5006df201c6` |

These exact native Step16 proof files (including their existing author/reviewer
attribution in that prior packet) are reused, not re-authored. The cached owner
project supplies `Step16Prep.LatticeWeight.lean` with exactly the same bytes
as its earlier `LatticeWeight.lean`. Importing independently built standalone
`LatticeWeight` and owner `Step16Prep.LatticeWeight` at once causes duplicate
Lean declaration error (`Step16Joint.box`). Therefore replay generates a local
`rebound/FourierCoefficients.lean` replacing only the original **first line**
`import LatticeWeight` with `import Step16Prep.LatticeWeight`; all following
bytes are verified via cmp. The adapted source SHA256 is
`a35c52dc9acef3c1b7dec7341272818bc40d3711717e5cc15fd96f0dc09678cd`.
`rebound/TorusReconstruction.lean` is completely byte-identical to the exact
prior source. These generated dependency sources are local-only replay
outputs, not new submitted proof files. Both have been replayed in the same
owner environment; the Mathlib AddCircleMulti and SmoothSeries dependencies
were already available. The prior physical Target import and owner assembly
are unchanged. No external Fourier theorem source/copyrighted donor code
copied into the new package.

Lean 4.32.0; Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`; prior
`joint-density/SHA256SUMS` exact lock still verified. These results eliminate
an analytical **hypothesis** from that earlier packet without pretending the
separate 4.19 SchwartzKernel donor is compiled here. Translations source
`5f988c639db34254db83b538ce41e709b3d2a66e`, Reflection
`beb174559c379ad9e4ffc9b8e89671e49aeee1ba` at the same source checkpoint.

## Remaining actual inputs / scope

This is an unconditional test-space density theorem and conditional physical
source transport/reconstruction receiver. It does not construct an actual
corrected full joint `Hierarchy` from unbounded product coefficients alone.
`corrected_jointPSD` still takes the same old/new continuous canonical
hierarchies and actual two-stage finite scalar source coefficient record,
including equality to their canonical product evaluations, finite D
no-cross/reflection, and original PSD. The same-hierarchy existence,
product multilinearity/physical uniform seminorm bounds, source convergence,
record binding and physical limiting covariance all remain as dictated by the
other Step16/17 suppliers. No separate *density* gap remains. No claim of full
Step17/18 or SYM theorem; no score or owner file touched.

## Reproduction

Run `./replay.sh`. It verifies exact prior source bytes and the previous
joint-density manifest, generates the two rebound dependencies, recompiles
both and all three new modules, audits the public declarations and 48 prior
Step16 theorem reports, and runs exact rational regressions of the scaling,
block/inverse/product relation and Schwartz weight compensation. The
regression kills wrong block order, missing common scaling, and forgotten
Schwartz weight factor; finite checks do not prove actual Fourier/Schwartz
convergence. `SHA256SUMS` pins only new proofs/docs/scripts; generated rebound
source copies and binary files are excluded. Independent review requested.
