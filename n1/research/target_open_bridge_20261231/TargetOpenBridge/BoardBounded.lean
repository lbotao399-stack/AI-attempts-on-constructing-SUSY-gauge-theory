import TargetOpenBridge.ChoiceSchedule
import TargetActualBoard.AtlasBridge
import TargetProductAtlas.JointSelection
import TargetCellBounds.SelectRows

/-!
# Finite-Lattice `bounded` Bridge (`BoardBounded`)

Bridges `TargetCellBounds` (`selected_bounds`, `EvenComparison`, `Realization`, `Certified`),
`TargetProductAtlas` (`JointBudget`, `common_selection`), and `TargetActualBoard`
(`ActualBoard`, `actual_expectation_shift`, `actual_expectation_linear_reflection`,
`ActualTwoVectorRP`, `ActualHomogeneousBounds`) directly into `#2395`'s `OpenInputs.bounded`
clause, and proves exact uniform cutoff-thinning (`RawArray.thin`, `LimitData.castThin`) so
the selected cutoff subsequence `φ` transfers every other `OpenInputs` field losslessly.
-/

set_option autoImplicit false
noncomputable section

namespace TargetOpenBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder TargetReconstruction.Cells
open TargetActualBoard
open scoped BigOperators SchwartzMap

/-! ## 1. Exact definitional bridge `JointBudget → OpenInputs.bounded` -/

/-- `TargetProductAtlas.JointBudget` on spacing `fixedSpacing p N` is definitionally
`OpenInputs.bounded`. -/
theorem openBounded_of_jointBudget
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hJ : JointBudget c N (fixedSpacing p N) β Z) :
    ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
      ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
        ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
          ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤
            B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f :=
  fun k l K hK hO => hJ k l K hK hO

/-- Given `Path` and `CenteredRows` (discharged unconditionally by `ChoiceSchedule`),
`MarkedOrders P` and `EvenComparison P` select a single uniform cutoff subsequence `φ` on
which `CutoffLimits`, `BoundedProducts`, `JointBudget`, and `#2395`'s `OpenInputs.bounded`
all hold simultaneously. -/
theorem openBounded_of_markedOrders_evenComparison
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (hOrd : MarkedOrders P) (hEven : EvenComparison P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CutoffLimits c (depths φ N) (fixedSpacing p (depths φ N)) (depths φ β) (depths φ Z) ∧
      BoundedProducts c (depths φ N) (fixedSpacing p (depths φ N)) (depths φ β) (depths φ Z) ∧
      JointBudget c (depths φ N) (fixedSpacing p (depths φ N)) (depths φ β) (depths φ Z) ∧
      (∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
        ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
          ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
            ‖latticeCorrelation (N := depths φ N m n) (p m / depths φ N m n)
                (depths φ β m n) c (depths φ Z m n) l f‖ ≤
              B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f) := by
  obtain ⟨φ, hφ, hcut, hbp⟩ := selected_bounds P hs hOrd hEven
  have hp : ProductEstimates c (depths φ N) (depths φ (fixedSpacing p N))
      (depths φ β) (depths φ Z) :=
    ((marked_orders_iff P hs).mp hOrd).thin (φ := fun _ => φ) (fun _ => hφ)
  have hJ : JointBudget c (depths φ N) (fixedSpacing p (depths φ N))
      (depths φ β) (depths φ Z) :=
    joint_budget hp hbp
  exact ⟨φ, hφ, hcut, hbp, hJ, openBounded_of_jointBudget hJ⟩

/-! ## 2. Uniform cutoff thinning of `RawArray` and `LimitData` -/

/-- Thin a `RawArray` uniformly along a cutoff subsequence `n ↦ φ n`. -/
def thinRawArray {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (φ : ℕ → ℕ) : RawArray p (depths φ N) (depths φ Z) where
  R := X.R
  E := X.E
  group := X.group
  module := X.module
  mul := X.mul
  finite := X.finite
  action := X.action
  countable := X.countable
  s := X.s
  semilinear := X.semilinear
  turn := X.turn
  turn_mul := X.turn_mul
  turn_linear := X.turn_linear
  θ := X.θ
  θ_conj := X.θ_conj
  θ_sq := X.θ_sq
  θ_turn := X.θ_turn
  Φ m n := X.Φ m (φ n)
  tame m n := X.tame m (φ n)
  parity m n := X.parity m (φ n)
  step m n := X.step m (φ n)
  b := X.b
  stable := X.stable
  target m n := X.target m (φ n)

theorem thinRawArray_value {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (φ : ℕ → ℕ) (m n : ℕ) (w : Word X.R) :
    (thinRawArray X φ).value c (depths φ β) m n w = X.value c β m (φ n) w :=
  rfl

theorem thinRawArray_bounded {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hB : X.Bounded c β) :
    (thinRawArray X φ).Bounded c (depths φ β) := by
  intro m w hw
  obtain ⟨B, hBm⟩ := hB m w hw
  exact ⟨B, hφ.tendsto_atTop.eventually hBm⟩

theorem thinRawArray_cutoffLimit_iff {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (φ φ' : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) :
    (thinRawArray X φ).CutoffLimit c (depths φ β) φ' S ↔ X.CutoffLimit c β (φ ∘ φ') S :=
  Iff.rfl

theorem thinRawArray_laws {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlaws : ∀ φ' S, StrictMono φ' → X.CutoffLimit c β φ' S → X.Laws S) :
    ∀ φ' S, StrictMono φ' → (thinRawArray X φ).CutoffLimit c (depths φ β) φ' S →
      (thinRawArray X φ).Laws S := by
  intro φ' S hφ' hS
  have h := hlaws (φ ∘ φ') S (hφ.comp hφ') hS
  exact ⟨h.rotation, h.reflection, h.many⟩

/-- Transport `LimitData` losslessly from `X` to `thinRawArray X φ`
(all raw-label data `R, E, turn, θ, b` are definitionally unchanged). -/
def castThinLimitData {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {W : Word X.R → ℂ} (φ : ℕ → ℕ)
    (Y : LimitData X W) : LimitData (thinRawArray X φ) W where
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
  laws := Y.laws
  labels := Y.labels
  flux := Y.flux
  interaction := Y.interaction

/-! ## 3. Actual `Paper.expectation` board symmetries and chessboard certificate hooks -/

/-- Unconditional torus shift invariance on `Paper.expectation` (`TargetActualBoard.TorusShift`). -/
theorem actualBoard_expectation_shift {N : ℕ+} (β : ℝ) (c : SU2 → ℝ)
    (q : Index) (O : Observable N) :
    expectation β c (shiftObs q O) = expectation β c O :=
  actual_expectation_shift β c q O

/-- Unconditional linear reflection invariance on `Paper.expectation`
(`TargetActualBoard.TorusReflection`). -/
theorem actualBoard_expectation_linear_reflection {N : ℕ+} (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (O : Observable N) :
    expectation β c (reflectObs μ O) = expectation β c O :=
  actual_expectation_linear_reflection μ β hc O

/-- Direct `TargetCellBounds.Certified` certificate on `Paper.expectation` from `ActualBoard`
(with vacuum positivity discharged unconditionally by `Paper.step03` and shift invariance
discharged unconditionally by `actual_expectation_shift`). -/
theorem actualBoard_certified {N : ℕ+} {H m : ℕ} [NeZero H] {k : ℕ} {X : Type} [Finite X]
    {tag : X → Cell H} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i) :
    Certified H p b C E (expectation β c (B.obs a)) :=
  B.certified β hc hf hrp ha hlayout

/-- Direct volume-independent uniform chessboard bound on `Paper.expectation` from `ActualBoard`. -/
theorem actualBoard_uniform_expectation_bound {N : ℕ+} {H m : ℕ} [NeZero H] {k : ℕ}
    {X : Type} [Finite X] {tag : X → Cell H} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i)
    (hC : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i) :
    ‖expectation β c (B.obs a)‖ ≤ (E * C) ^ k * ∏ i, b i :=
  B.uniform_expectation_bound β hc hf hrp ha hlayout hC hr hb

/-- Schedule-level chessboard `OpenInputs.bounded` bridge on any `OpenChoiceSchedule`. -/
theorem OpenChoiceSchedule.openBounded_of_chessboard (S : OpenChoiceSchedule)
    (hOrd : MarkedOrders S.path) (hEven : EvenComparison S.path) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
        ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
          ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
            ‖latticeCorrelation (N := (S.thin hφ).N m n) ((S.thin hφ).p m / (S.thin hφ).N m n)
                ((S.thin hφ).β m n) (S.thin hφ).c ((S.thin hφ).Z m n) l f‖ ≤
              B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f := by
  obtain ⟨φ, hφ, _, _, _, hbd⟩ :=
    openBounded_of_markedOrders_evenComparison S.path S.centered hOrd hEven
  exact ⟨φ, hφ, hbd⟩

end TargetOpenBridge
