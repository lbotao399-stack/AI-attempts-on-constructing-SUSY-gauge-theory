import TargetOpenBridge.DerivativeBridge
import TargetReconstruction.OpenInputs

/-!
# Reduced Master Theorem (`ReducedRoot`)

Defines `ReducedOpenInputs` (and its flexible-schedule companion `ParamReducedOpenInputs`),
containing ONLY the genuinely open remaining clauses after wiring our verified packages into
`#2395`'s `TargetReconstruction.OpenInputs`:

- **Section 1 Choices (`cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`, `blocks`)**:
  All seven discharged unconditionally in `ReducedOpenInputs` via `Step13Schedule` +
  `centered_grid` + `parityBlock` (`ChoiceSchedule`).
- **Section 2 Finite-Lattice `bounded`**:
  Replaced cleanly by chessboard `MarkedOrders P` + `EvenComparison P` (`BoardBounded`,
  via `TargetCellBounds.selected_bounds` + `TargetProductAtlas.joint_budget`, selecting a
  common cutoff subsequence `φ` and thinning `RawArray` losslessly).
- **Section 4 `LimitData.laws.derivative`**:
  Removed from `ReducedLowerLaws` and discharged directly from finite-lattice
  `RawDifference X` + algebraic quotient compatibility `diff_proj : ∀ μ r, π (D.D μ r) = d μ (π r)`
  (`DerivativeBridge`, via `OneSite.Difference` + `Bounds.Diagonal.equicontinuous_slot` +
  `TargetExactClauses.SchwartzDifference` + `PointsFromWords` + `DerivativeLaw`).
- **Master Routing**:
  `ReducedOpenInputs.toOpenInputs` and `superYangMills_of_reducedOpenInputs` route directly
  through `#2395`'s `TargetReconstruction.superYangMills_of_openInputs`.
-/

set_option autoImplicit false
noncomputable section

namespace TargetOpenBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder TargetReconstruction.Cells
open TargetExactClauses
open scoped BigOperators SchwartzMap

/-! ## 1. `ReducedLowerLaws` and `ReducedLimitData` (without `laws.derivative`) -/

/-- `#2395`'s `LowerLaws` with the `derivative` clause removed (discharged by `DerivativeBridge`). -/
structure ReducedLowerLaws {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : Word V → ℂ) (M : Submodule ℂ V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) : Prop where
  conserved : ∀ α, NullOn W M (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))
  w_ne : w ≠ 0
  upper : ∀ α, NullOn W M (δ α (j (unit (.bilinear true))) - w • j (varied α))
  lower : ∀ α, NullOn W M (δ α (j (unit (.bilinear false))))

/-- `#2395`'s `LimitData` with `laws.derivative` replaced by the algebraic projection
`diff_proj : ∀ μ r, π (hD.D μ r) = d μ (π r)` from the finite-lattice `RawDifference`. -/
structure ReducedLimitData {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (hD : RawDifference X) (W : Word X.R → ℂ) where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Paper.Field → ℂ)
  j : (Paper.Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  π : X.R →ₗ[ℂ] V
  onto : Function.Surjective π
  kernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0
  rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r)
  star : ∀ r, π (X.θ • r) = o.star (π r)
  label : ∀ u, π (X.b u) = timed j u
  faithful : ∀ u, timed j u = 0 → X.b u = 0
  diff_proj : ∀ μ r, π (hD.D μ r) = d μ (π r)
  W' : Word V → ℂ
  limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w
  M : Submodule ℂ V
  finite : FiniteDimensional ℂ M
  approximated : Approximated W' M
  momentum : MomentumOn W' M
  algebra : AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α))
  variation : LowerVariation o W' M j d δ z y R n
  laws : ReducedLowerLaws W' M j d δ z y w
  labels : TargetLabels o o' j
  flux : UpperFluxLaws o (pointsOf W') j δ z y
  interaction : ShortDistance o (pointsOf W') j
attribute [instance] ReducedLimitData.group ReducedLimitData.module

/-- Construct full `#2395` `LimitData` from `ReducedLimitData` by discharging `laws.derivative`
via `limitData_derivative_of_rawDifference`. -/
def ReducedLimitData.toLimitData
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {hD : RawDifference X}
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m)
    (hperiods : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hlawsS : X.Laws S)
    (Y : ReducedLimitData X hD W) : LimitData X W where
  V := Y.V
  group := Y.group
  module := Y.module
  o := Y.o
  o' := Y.o'
  j := Y.j
  d := Y.d
  δ := Y.δ
  z := Y.z
  y := Y.y
  w := Y.w
  R := Y.R
  n := Y.n
  π := Y.π
  onto := Y.onto
  kernel := Y.kernel
  rot := Y.rot
  star := Y.star
  label := Y.label
  faithful := Y.faithful
  W' := Y.W'
  limit := Y.limit
  M := Y.M
  finite := Y.finite
  approximated := Y.approximated
  momentum := Y.momentum
  algebra := Y.algebra
  variation := Y.variation
  laws :=
    { derivative := limitData_derivative_of_rawDifference hD hcutoff hperiod hperiods hcells hsites
        hφ hψ hS hW hlawsS Y.o Y.j Y.d Y.π Y.onto Y.kernel Y.rot Y.star Y.label Y.faithful
        Y.W' Y.limit Y.M Y.momentum Y.approximated Y.diff_proj
      conserved := Y.laws.conserved
      w_ne := Y.laws.w_ne
      upper := Y.laws.upper
      lower := Y.laws.lower }
  labels := Y.labels
  flux := Y.flux
  interaction := Y.interaction

/-! ## 2. General parameterized reduced inputs on any `OpenChoiceSchedule` -/

/-- Reduced `OpenInputs` parameterized over any `OpenChoiceSchedule` (allowing arbitrary
`centered_grid` schedules `ℓ, H, M, β, Z` while still replacing `bounded` with
`MarkedOrders + EvenComparison` and discharging `laws.derivative` via `RawDifference`). -/
structure ParamReducedOpenInputs where
  schedule : OpenChoiceSchedule
  X : RawArray schedule.p schedule.N schedule.Z
  diff : RawDifference X
  words : X.Bounded schedule.c schedule.β
  markedOrders : MarkedOrders schedule.path
  evenComparison : EvenComparison schedule.path
  laws : ∀ φ S, StrictMono φ → X.CutoffLimit schedule.c schedule.β φ S → X.Laws S
  rest : ∀ φ ψ S W, StrictMono φ → StrictMono ψ →
    X.CutoffLimit schedule.c schedule.β φ S → PeriodLimit ψ S W →
    Nonempty (ReducedLimitData X diff W)

/-- Route `ParamReducedOpenInputs` directly into `#2395`'s `TargetReconstruction.OpenInputs`. -/
def ParamReducedOpenInputs.toOpenInputs (I : ParamReducedOpenInputs) : OpenInputs :=
  let hsel := openBounded_of_markedOrders_evenComparison
    I.schedule.path I.schedule.centered I.markedOrders I.evenComparison
  let φ := hsel.choose
  have hφ : StrictMono φ := hsel.choose_spec.1
  have hbd := hsel.choose_spec.2.2.2.2
  let S' := I.schedule.thin hφ
  { c := S'.c
    p := S'.p
    N := S'.N
    β := S'.β
    Z := S'.Z
    X := thinRawArray I.X φ
    cutoff := S'.cutoff
    period := S'.period
    periods := S'.periods
    cells := S'.cells
    sites := S'.sites
    coupling := S'.coupling
    blocks := S'.blocks
    words := thinRawArray_bounded hφ I.words
    bounded := hbd
    laws := thinRawArray_laws hφ I.laws
    rest := fun φ' ψ S W hφ' hψ hS hW =>
      (I.rest (φ ∘ φ') ψ S W (hφ.comp hφ') hψ hS hW).elim fun Y =>
        ⟨castThinLimitData φ
          (Y.toLimitData I.schedule.cutoff I.schedule.period I.schedule.periods
            I.schedule.cells I.schedule.sites (hφ.comp hφ') hψ hS hW
            (I.laws (φ ∘ φ') S (hφ.comp hφ') hS))⟩ }

theorem superYangMills_of_paramReducedOpenInputs (h : Nonempty ParamReducedOpenInputs) :
    Paper.SuperYangMills :=
  superYangMills_of_openInputs (h.map ParamReducedOpenInputs.toOpenInputs)

/-! ## 3. Headline `ReducedOpenInputs` (all 7 Section 1 choices discharged on `Step13Schedule`) -/

/-- Headline reduced input structure for `#2395`:
- All seven Section 1 choice clauses (`cutoff`, `period`, `periods`, `cells`, `sites`,
  `coupling`, `blocks`) are **completely discharged unconditionally** on `Step13Schedule` +
  `centered_grid` + `parityBlock Z₀`.
- Finite-lattice `bounded` is replaced by chessboard `MarkedOrders` + `EvenComparison`.
- `LimitData.laws.derivative` is removed from `ReducedLowerLaws` and replaced by
  `RawDifference X` + `diff_proj`.
- Every genuinely open analytic, Ward, reflection-positivity, and short-distance clause is
  isolated explicitly and honestly. -/
structure ReducedOpenInputs where
  Z₀ : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ
  X : RawArray step13Period step13Sites (parityBlock Z₀)
  diff : RawDifference X
  words : X.Bounded canonicalCutoff step13Beta
  markedOrders : MarkedOrders (defaultStep13Schedule Z₀).path
  evenComparison : EvenComparison (defaultStep13Schedule Z₀).path
  laws : ∀ φ S, StrictMono φ → X.CutoffLimit canonicalCutoff step13Beta φ S → X.Laws S
  rest : ∀ φ ψ S W, StrictMono φ → StrictMono ψ →
    X.CutoffLimit canonicalCutoff step13Beta φ S → PeriodLimit ψ S W →
    Nonempty (ReducedLimitData X diff W)

/-- Convert `ReducedOpenInputs` to `ParamReducedOpenInputs`. -/
def ReducedOpenInputs.toParam (I : ReducedOpenInputs) : ParamReducedOpenInputs where
  schedule := defaultStep13Schedule I.Z₀
  X := I.X
  diff := I.diff
  words := I.words
  markedOrders := I.markedOrders
  evenComparison := I.evenComparison
  laws := I.laws
  rest := I.rest

/-- Route `ReducedOpenInputs` directly into `#2395`'s `TargetReconstruction.OpenInputs`. -/
def ReducedOpenInputs.toOpenInputs (I : ReducedOpenInputs) : OpenInputs :=
  I.toParam.toOpenInputs

/-- Headline master theorem: `Nonempty ReducedOpenInputs → Paper.SuperYangMills`,
routing directly through `#2395`'s `TargetReconstruction.superYangMills_of_openInputs`. -/
theorem superYangMills_of_reducedOpenInputs (h : Nonempty ReducedOpenInputs) :
    Paper.SuperYangMills :=
  superYangMills_of_openInputs (h.map ReducedOpenInputs.toOpenInputs)

end TargetOpenBridge
