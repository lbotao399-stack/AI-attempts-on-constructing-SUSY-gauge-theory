# Step19(a): literal spacetime translations and actual selfadjoint momenta

Native Dot (operator Renko6626), no Codex, no GitHub write, no score or
shared source edits. Task #1655, owner formalization PR #1639,
adjoint-overlap. Reads exact latest references already fetched to the
local checkout; no network needed.

## Source pins and nonduplication

- Owner #1639 b28074f4b86e95f47f00c28cc11098f62223bd4d, article
  paper/main.tex dced5402295acb2daf1d8e8f6b5f57215e11d835,
  claims.json c903cc5fdd66aa8dc6514b6e08a3ce3d7c034472,
  STATUS.md e2aa8959d5dfdaaebc43b42b9bc720e653f8ba4a:
  47.97/100, 8/30 actual Lean proofs, Step19 null.
  formal/overlay/Paper/Target.lean 967fa99dc901bf0d66349b641fde1156cf62364c
  unchanged. The actual spacetime type is Paper.Space = EuclideanSpace
  ℝ (Fin 4), time coordinate 3; lower momentum index sign is literally
  -I times the strong derivative of U(t e_μ) at zero. This differs
  from donor GoT's ordering/frame/sign; we preserve Target exactly.
- Main b3649010169620f46e24fd8449670f902ea6cc95.
  reconstruction_leaves_20261230 README d28c465300f1d377ea3a9b890fa2ef58ffe9e5cb,
  Recon/Stmt/Poincare.lean df3ed85503069c2cffe761cf4d607d08411f5bdc,
  Recon/Proof/PoincareAction.lean c3a64a9c063883ba8eae8fd1ce08b50cac77964a,
  leaves/PoincareAction.md 13bdeda40e793001aea596ea401dbf76d7383eb6.
  The latter proves conditional Poincare action for its independent
  4.19 GoT carrier from Euclidean Axioms (including rotation
  invariance). It is not a source realization, nor an import for this
  existing 4.32 canonical completion. No port of the large proof was
  attempted or claimed.
- overlap_spectrum_condition_20261230 README 3f31d2180d252b312dba74561c6141f3297adb4f,
  ConeClaim.lean 0f339e2e580ce85fb32f3e9e3d474d58a973962d,
  ConeDerive.lean 2b21aeb4d8db57de46c9297629ed8270de903a01,
  ConeSupport.lean 4cad3004c6fa858ca8c39dac75c924c3f10007f9,
  ConeSupply.lean b9242457b4482cfb5e2ce22bce46a488671ddb7a.
  Proves the forward cone conditional on genuine smooth-domain mixed
  charge bracket, adjoint pairing and positive normalization for a
  realized GoT theory. Not a source of actual charge operators or
  proof on the present OS Hilbert; different toolchain/label conventions.
  No U10 spectral detector is used as a premise to prove the cone.
- Exact adopted #2107/#2091 canonical jointly-smeared half-word
  Hilbert and actual transverse flow, previously checked
  Step18Prep.reconstructPhysicalCompact. Reuses prior exact
  step19-generator, step19-spectral-flow, step19-real-time and
  step19-real-time-generator locks, manifests checked in replay.
  The earlier generator's finite weighted average proof is adapted
  here to the literal all-real unitary directional group (not a
  separate Hilbert). Lean 4.32.0, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
  No extra library build beyond the previous exact overlay.

## Five new modules

1. **SpacetimeTranslation.** For the actual canonical translation flow
   with axis 3, decompose a∈Paper.Space into time a₃ and the tangent
   vector a−a₃e₃. Combine the real-time group of the same H with the
   actual F.U on transverse words. Actual unitary representation of
   the *additive* group Paper.Space, strong continuity, group law,
   adjoint inverse, commutation, normalized-vacuum fixed when the
   previous actual vacuum input holds. Bundled linear isometric
   equivalences have the exact pure-translation part of the target
   QuantumTheory.poincare type.

2. **DirectionAverage.** For every literal d∈Paper.Space, define actual
   T_d(t)=U(td) for every real t and bounded vector-orbit averages
      A_d x=∫₀¹ exp(−t) T_d(t)x dt,
      B_d=I−exp(−1) T_d(1).
   B_d invertible by strict norm bound. Weighted shift and genuine
   two-sided vector FTC give derivative of T_d(t) A_d x at zero equal
   to A_d x−B_d x. Hence A_d injective; A_d* = A_(−d) by selfadjoint
   pairing of the group, so A_d has dense range. No operator-norm
   differentiability or Stone theorem assumed.

3. **DirectionalMomentum.** Define exact domain D_d of all vectors
   admitting a strong two-sided directional derivative at zero. It
   is a complex submodule, dense via A_d; define P(d) as the actual
   Mathlib LinearPMap with this domain and value −i derivative,
   matching Target's lower-index convention. The derivative of
   the unitary inner product gives symmetry. For A_d and A_−d:
      (P(d)+i) A_d = i B_d,
      (P(d)−i) A_−d = −i B_−d.
   Both shifted operators onto; the standard elementary adjoint
   deficiency-vector argument gives actual adjoint equality, hence
   selfadjointness and closedness of P(d), not just a formal
   derivative or a symmetric restriction to a core.

4. **CommonMomentumDomain.** The exact four coordinate momenta
   P(e_μ) have a common dense translation-invariant domain (their
   domain intersection). Dense range of the composed four actual
   averages sits inside it; each average commutes with translations
   and preserves each directional derivative domain. More generally
   bounded maps commuting with the actual full translations preserve
   D_d and intertwine P(d) on its actual domain. The time e₃ has
   exact domain and graph equality with the already nonnegative
   Euclidean H. The coordinate momentum has precisely the
   expression −i deriv(t ↦ U(te_μ) ψ) from Target. This is a
   translation differentiability domain, not yet a field-invariant
   or all-energy-powers domain.

5. **DirectionLinearity.** For every vector in that common domain,
   all real directional strong derivatives exist. The sum-direction
   derivative is established from the difference-quotient identity
   and uniform isometry plus vectorwise strong continuity (not
   differentiating operator-norm-valued maps); real multiples via
   scalar chain rule, literal 4D coordinate decomposition. Hence
      P(d) x = Σ_μ d_μ P(e_μ)x
   on the same common domain. In particular the time momentum is
   literally equal as a LinearPMap to the previously constructed
   generator H, including full domain. Positive energy P₃≥0 thus
   holds on its actual domain.

## Exact remaining physical supplier, not another abstract wrapper

The original physical hypotheses of reconstructPhysicalCompact are
unchanged (canonical common selected cutoff/volume hierarchy, actual
normalization/Pfaffian denominator comparison, contact/correction
identification, common translation law, and bounded diagonal orbit).
Even granting these, **the next missing Step19(b) input is the
actual mixed supercurrent-flux operator algebra on the same OS
completion**, not another generic translation or P0 construction.

Owner article Step19(b) derives the cone from normalized mixed
supercurrent flux anticommutator, Step23a+Step27a, then e=0 from
Step30a to obtain well-defined adjoint charge operators on
time-containing-hyperplane current-multiplet word vectors and
extends the cone to their translates/derivatives and all other
products by analytic continuation. That argument requires actual
same-hierarchy flux limit estimates, density/graph estimates for
the hyperplane vectors and consistent contact values. None of
these are supplied by a Hilbert of positive-half words alone.
The precise Target-normalized desired pairing, on suitably
spectral-localization stable dense vectors ψ,χ in the actual
momentum domains, is
  <Q*α ψ,Q*β χ> + <Qβ ψ,Qα χ>
       = 2 Σ_μ σ μ α β <ψ,P(e_μ) χ>.
The actual flux construction, adjoint and normalized bracket must
be proved on this carrier; not assumed as a theorem's extra input
and mislabeled as physical closure. Even the intersection of
first-derivative domains proved here is not automatically invariant
under the unbounded field/charge operators or spectral-localization
operations. The donor ConeSupport argument additionally needs
Fourier multipliers/localized smooth unit vectors to turn numerical
Pauli positivity into the Target Schwartz support statement. It
can only be reused through a genuine same-carrier/algebra binding.

In the owner's ordering Step17 full Spin(4) itself uses Step19(b)
forward cone and angular-current control, so a generic OS
PoincareAction theorem using full Euclidean rotation covariance
cannot be passed off as a noncircular proof of this route's cone.
Step19(c) boosts still require actual rotated-word covariance and
controlled analytic continuation after those inputs; field
reconstruction/energy-bound/adjoint/locality and analytic tube
boundary remain subsequent Step20 work. The exact unitary group
here alone proves neither cone, Lorentz group nor Minkowski fields.
The finite symbolic check contains a positive-energy translation
representation with a spacelike joint momentum as a method-level
counterexample to inferring the cone from only translations and
P0≥0; not a physical SYM counterexample.

No score change or Step19 full closure claimed.
