# Independent R94 review: actual fixed-offset Wilson curvature limit

**Verdict: PASS within the stated microscopic, strict-strip scope.**
Human operator Renko6626; distinct native Dot GPT-6.2 Astra reviewer
r94_maxwell_review, AI mathematical/source review, not human refereeing.
Exact candidate: Git blob 690f98573a880ecdf6849b63c49adbe3049f7804,
SHA256 a67670423b2e5fe26a382294ec6dfe335d197c75fcbe4b839615e2ad4b61f22a,
PR #303 parent 54affc94e0b621373a2495bf75c22a664a1f3655. No Codex
and no review of any change to score, regulator or acceptance.

* I checked the imported R84 fundamental defect moments, R83 (2) genuine
  compressed Pfaffian-force mean bound, and R93 uniform-in-length
  adjoint strip inequality. The R93 trace has the Gauss projector on
  the outside; this review does not assume a positive Pfaffian or
  positivity of the compressed physical transfer. All imports are used
  on the compatible R93 calendars, not all possible torus parities.
* Fixed root-path charts are legitimate: a contractible finite loop is
  a finite product of conjugated plaquettes, so its deviation is small
  in all fixed moments. Root-to-moving-base transports themselves need
  not be close to identity. Periodic wrapping is absent only after
  fixing the cylinder. The common root conjugation in shifting charts
  can be removed by averaging the **test** over the deterministic color
  group; no independence of the random open transport is presumed.
  There is also a proof without stationarity below.
* For U=cI+T(u), T_a=-i sigma_a/2, -tr(T(v)U)/2=v.u/4 and
  |u|²=4(1-c²). The inserted link derivative of the rooted based face
  has signed forward-coboundary coefficient at leading order.
  Differentiating the root frame contributes a commutator, hence costs
  the small traceless part of the plaquette. The unscaled vector field
  has uniformly bounded divergence for a fixed finite compact test:
  even if a root path uses the varied link, differentiating its finite
  product costs only O_h(1). Dividing by sqrt(beta) suppresses both
  this term and the actual R83 per-link fermion force. In contrast,
  the elementary Wilson force multiplied by sqrt(beta) retains
  precisely <F,dh>/4. Compact support prevents an extensive summation
  error. Uniform integrability justifies all fixed moment limits.
* Applying the Ward equation to exp(i F(u+t v)) gives the ODE
  phi'=-4(<u,v>+t||v||²) phi for exact v. The cross-second-moment
  equation makes the extension of F(v) to closed-range test directions
  an L² isometry times 2. Extending the ODE identity by L² continuity
  identifies G on the exact subspace, and subtraction of the projection
  gives a residual independent of G. In particular, the proof does
  not assume the whole infinite random field is an l² vector.
* Closedness follows from fixed-chart curl linearization. The residual
  is closed and coclosed in the discrete distribution sense; the
  cubical Hodge Laplacian is the scalar lattice Laplacian on each face
  component, also with forward staggered base conventions. Each
  component has an L² bound uniform in the site, independent of any
  possible nonstationarity of the root chart. Scalarization against
  an arbitrary fixed L² random variable gives a bounded harmonic
  function on Z^4. Its torus-distribution Fourier transform is supported
  at zero, so boundedness makes it constant. Consequently the entire
  possible residual is a spatial constant random two-form H.
* R93's **same C for all j** is essential: pass a fixed width-one,
  length-j strip to the subsequential limit first. The fundamental
  near-identity expansion of its adjoint holonomy yields the curl sum
  with cross-product norm squared 2|sum F|². Even without independence,
  ||jH||_2 <= ||sum F||_2 + ||sum G||_2 = O(sqrt j), the second term
  by contraction of P and the first by the real charged strip estimate.
  Now j increases in this one limiting law. This removes H. No
  growing-loop linearization at finite beta has been used.
* The exact identity beta I=|F|²/8+beta I²/2, rank-three oriented
  plaquette projection and three colors give beta E I -> 3/4 and
  beta E e_s -> 9/2. As separate checks, beta I converges to
  chi-square(3)/4 with variance 3/8, and the covariance coefficient
  is 3*2*4²/8²=3/2 multiplying the squared projector entry. Smooth
  dyadic localization of the bounded degree-zero singular symbol at
  the only zero of the difference covector gives O((1+|h|)^-4);
  squaring and finite symmetric stenciling give O((1+|h|)^-8) in
  the **limiting** energy kernel. This says nothing about uniform
  rates when h grows like 1/a. Bounded original signed cylinder
  comparison, and fixed polynomial moment comparison, follow after
  common color averaging; this is not a positive finite-cutoff
  probability theorem for the signed path integral.

**Independent executions.** From lean-tools/audit with the project's
Lean 4.36.0 on PATH, I ran
`lake env lean -t0 -DwarningAsError=true .../MaxwellLimitAlgebra.lean`
(blob 1430c2b8b918999a2015c0f1e5ecef264e74c0aa): nine finite helpers
passed; axioms were subsets of propext, Quot.sound, Classical.choice,
no sorryAx. I ran `python3 -I -B r94_research/verify_maxwell_limit.py`
(blob ee5765c246fe2ad62806176545de9da7ac33125a): 256 exact periodic
modes including the zero mode, 256 supplementary rational-phase
modes, normalization and nine harmonic-exclusion controls passed.
These verify the executed symbol/normalization algebra, **not** the
probabilistic scaling theorem in Lean.

The result is the local UV tangent law and the order-of-limits
statement for the actual **energy**, not a measurement of the physical
mass-source residual, the intermediate transfer spectrum, any tuned
trajectory, or restoration of rotations on the D10 hierarchy.

**Separate pressure corollary: PASS.** I reviewed
actual_maxwell_pressure_average.md, Git blob
2d2d4f8799f3f1e0fd51f151406eca3aa6a8b3fa, SHA256
7a7442e6a681d1022f4682ec61e8232b7d9e17f4953109d246c2f079c810a9dc.
R92 §2 explicitly requires the common compact-uniform native constants
and compatible tilings; the same subsequence uniqueness argument gives
uniform beta times the one-site energy limit on that rectangle.
At fixed u,N the mass does not vary in lambda. The original signed
finite pressure derivative, integration by parts with lambda², and the
limit of both boundary terms give exactly (9/2)(lambda2-lambda1).
R92 (2)–(4), the equality of site/cell zero modes, and R78 comparison
sandwich the true positive Fourier maximum to the same accuracy. The
sum of the limiting Wick covariances separately equals (3/2) times
the integrated projection trace 3, because each orientation has total
stencil weight one. This matching is not unaveraged susceptibility
convergence, positivity of the spatial tail, or a physical H3 bound.
