import TargetExactClauses.Step13Schedule
import TargetExactClauses.SchwartzDifference
import TargetExactClauses.DerivativeLaw

/-! Check the exported theorems of `TargetExactClauses` across all 3 modules. -/

set_option autoImplicit false
noncomputable section

namespace ExactClausesClient
open TargetExactClauses TargetReconstruction TargetReconstruction.UniformOrder
  Filter Topology Set MeasureTheory Complex Paper
open scoped BigOperators SchwartzMap ContDiff

universe u

/-! ## 1. `TargetExactClauses.Step13Schedule` (6 theorems) -/

example {ℓ : ℝ} (hℓ : 0 < ℓ) {H : ℕ → ℕ}
    (hHpos : ∀ m, 0 < H m) (hHtop : Tendsto (fun m => (H m : ℝ)) atTop atTop) :
    ∃ (B : ℕ+) (c : SU2 → ℝ),
      ∀ (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
        (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
        let N := tiledSize B dyadicTiles
        let d := cellPeriod ℓ H
        let a := fixedSpacing d N
        let β := step13Coupling d N
        Path c N a β Z ∧
        CenteredRows N c ∧
        (∀ m n, (N m n : ℝ) * a m n = d m) ∧
        Tendsto d atTop atTop ∧
        (∃ ℓ₀ > 0, ∀ᶠ i in atTop, ∃ k : ℕ, d i = 2 * (k : ℝ) * ℓ₀) :=
  step13_centered_schedule hℓ hHpos hHtop

example :
    ∃ (B : ℕ+) (c : SU2 → ℝ) (d : ℕ → ℝ) (M N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      N = tiledSize B M ∧
      a = fixedSpacing d N ∧
      IsCutoff c ∧
      (∀ m n, 0 < a m n) ∧
      (∀ m, Tendsto (a m) atTop (𝓝 0)) ∧
      (∀ m, Tendsto (β m) atTop atTop) ∧
      (∀ R : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, R ≤ (N m n : ℝ) * a m n) ∧
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) ∧
      Path c N a β Z ∧
      CenteredRows N c ∧
      (∀ m n, (N m n : ℝ) * a m n = d m) ∧
      Tendsto d atTop atTop ∧
      (∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * (H : ℝ) * ℓ) :=
  step13_concrete_choice

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {S : Set V} (hS : S.Countable) (hspan : Submodule.span ℂ S = ⊤) :
    ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤ :=
  countable_of_countable_span hS hspan

example (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤ :=
  countable_of_finiteDimensional V

example :
    ∃ b : ℕ → (Paper.Field → ℂ), Submodule.span ℂ (Set.range b) = ⊤ :=
  countable_target_fields

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : ℕ → Submodule ℂ V) (hfin : ∀ n, FiniteDimensional ℂ (W n))
    (hcov : (⨆ n, W n) = ⊤) :
    ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤ :=
  countable_of_graded_finiteDimensional W hfin hcov

/-! ## 2. `TargetExactClauses.SchwartzDifference` (6 theorems) -/

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ p q (backwardDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| :=
  backwardDiffQuot_seminorm_bound e f p q

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ p q (centralDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| :=
  centralDiffQuot_seminorm_bound e f p q

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) :
    Tendsto (fun t : ℝ => backwardDiffQuot e t f) (𝓝[≠] 0) (𝓝 (-partialDeriv e f)) :=
  tendsto_backwardDiffQuot e f

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) :
    Tendsto (fun t : ℝ => centralDiffQuot e t f) (𝓝[≠] 0) (𝓝 (-partialDeriv e f)) :=
  tendsto_centralDiffQuot e f

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) (s : Finset (ℕ × ℕ)) :
    Tendsto (fun t : ℝ => s.sup (schwartzSeminormFamily ℂ E ℂ) (backwardDiffQuot e t f - (-partialDeriv e f)))
      (𝓝[≠] 0) (𝓝 0) :=
  tendsto_gauge_backwardDiffQuot e f s

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (f : 𝓢(E, ℂ)) (s : Finset (ℕ × ℕ)) :
    Tendsto (fun t : ℝ => s.sup (schwartzSeminormFamily ℂ E ℂ) (centralDiffQuot e t f - (-partialDeriv e f)))
      (𝓝[≠] 0) (𝓝 0) :=
  tendsto_gauge_centralDiffQuot e f s

/-! ## 3. `TargetExactClauses.DerivativeLaw` (8 theorems) -/

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A_v A_dv : ArrayForm E} {a : ℕ → ℕ → ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (ha_zero : ∀ m, Tendsto (a m) atTop (𝓝 0))
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hbound : ∀ K, IsCompact K → K ⊆ U → UniformBound A_v K)
    {e : E} {f : 𝓢(E, ℂ)} (hf : f ∈ testsOn K₀)
    (hdiff : ∀ᶠ m in atTop, ∀ᶠ n in atTop, A_dv m n f = A_v m n (backwardDiffQuot e (a m n) f))
    {g : ℕ → ℕ} (hg : StrictMono g) {S_dv S_v : ℕ → ℂ} {z_dv z_v : ℂ}
    (hinner_dv : ∀ᶠ m in atTop, Tendsto (fun n => A_dv m n f) atTop (𝓝 (S_dv m)))
    (houter_dv : Tendsto (fun i => S_dv (g i)) atTop (𝓝 z_dv))
    (hinner_v : ∀ᶠ m in atTop, Tendsto (fun n => A_v m n (partialDeriv e f)) atTop (𝓝 (S_v m)))
    (houter_v : Tendsto (fun i => S_v (g i)) atTop (𝓝 z_v)) :
    z_dv = -z_v :=
  arrayForm_limit_derivative_of_backwardDiff ha_pos ha_zero hU hK₀ hKU hbound hf hdiff
    hg hinner_dv houter_dv hinner_v houter_v

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A_v A_dv : ArrayForm E} {a : ℕ → ℕ → ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (ha_zero : ∀ m, Tendsto (a m) atTop (𝓝 0))
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hbound : ∀ K, IsCompact K → K ⊆ U → UniformBound A_v K)
    {e : E} {f : 𝓢(E, ℂ)} (hf : f ∈ testsOn K₀)
    (hdiff : ∀ᶠ m in atTop, ∀ᶠ n in atTop, A_dv m n f = A_v m n (centralDiffQuot e (a m n) f))
    {g : ℕ → ℕ} (hg : StrictMono g) {S_dv S_v : ℕ → ℂ} {z_dv z_v : ℂ}
    (hinner_dv : ∀ᶠ m in atTop, Tendsto (fun n => A_dv m n f) atTop (𝓝 (S_dv m)))
    (houter_dv : Tendsto (fun i => S_dv (g i)) atTop (𝓝 z_dv))
    (hinner_v : ∀ᶠ m in atTop, Tendsto (fun n => A_v m n (partialDeriv e f)) atTop (𝓝 (S_v m)))
    (houter_v : Tendsto (fun i => S_v (g i)) atTop (𝓝 z_v)) :
    z_dv = -z_v :=
  arrayForm_limit_derivative_of_centralDiff ha_pos ha_zero hU hK₀ hKU hbound hf hdiff
    hg hinner_dv houter_dv hinner_v houter_v

example {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {g : ℕ → ℕ}
    (hg : StrictMono g)
    (ha_pos : ∀ m n, 0 < a m n) (ha_zero : ∀ m, Tendsto (a m) atTop (𝓝 0))
    (hB : JointBudget c N a β Z) (hD : CompactDistributions c N a β Z g)
    {k : ℕ} (l_v l_dv : Fin k → Paper.Field) (i : Fin k) (μ : Fin 4)
    {K₀ : Set (Sites k)} (hK₀ : IsCompact K₀) (hO₀ : K₀ ⊆ ordered k)
    {T_v T_dv : supportModule K₀ →L[ℂ] ℂ}
    (hTv : ∀ f, T_v f = pairingValue (latticeForm c N a β Z l_v) g f.val ∧
      ∃ S : ℕ → ℂ, (∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l_v m n f.val) atTop (𝓝 (S m))) ∧
        Tendsto (fun j => S (g j)) atTop (𝓝 (T_v f)))
    (hTdv : ∀ f, T_dv f = pairingValue (latticeForm c N a β Z l_dv) g f.val ∧
      ∃ S : ℕ → ℂ, (∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l_dv m n f.val) atTop (𝓝 (S m))) ∧
        Tendsto (fun j => S (g j)) atTop (𝓝 (T_dv f)))
    (f : supportModule K₀)
    (hdiff : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      latticeForm c N a β Z l_dv m n f.val =
        latticeForm c N a β Z l_v m n (backwardDiffQuot (Deriv.step i μ) (a m n) f.val)) :
    T_dv f = -T_v ⟨partialDeriv (Deriv.step i μ) f.val,
      (tsupport_partialDeriv_subset _ f.val).trans f.property⟩ :=
  compactDistributions_derivative_of_backwardDiff hg ha_pos ha_zero hB hD l_v l_dv i μ
    hK₀ hO₀ hTv hTdv f hdiff

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F_v F_dv : ℕ → (𝓢(E, ℂ) →ₗ[ℂ] ℂ)} {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0))
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hbound : ∀ K, IsCompact K → K ⊆ U → ∃ (C : ℝ) (s : Finset (ℕ × ℕ)),
      ∀ᶠ n in atTop, ∀ f : 𝓢(E, ℂ), tsupport (f : E → ℂ) ⊆ K →
        ‖F_v n f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E ℂ) f)
    {e : E} {f : 𝓢(E, ℂ)} (hf : tsupport (f : E → ℂ) ⊆ K₀)
    (hdiff : ∀ᶠ n in atTop, F_dv n f = F_v n (backwardDiffQuot e (a n) f))
    {z_dv z_v : ℂ}
    (hlim_dv : Tendsto (fun n => F_dv n f) atTop (𝓝 z_dv))
    (hlim_v : Tendsto (fun n => F_v n (partialDeriv e f)) atTop (𝓝 z_v)) :
    z_dv = -z_v :=
  singleSequence_limit_derivative_of_backwardDiff ha_pos ha_zero hU hK₀ hKU hbound hf hdiff
    hlim_dv hlim_v

example {k : ℕ} {U : Set (Fin k → Space)}
    (hU : IsOpen U) {h : (Fin k → Space) → ℂ} (hh : ContinuousOn h U)
    (hint : ∀ f : 𝓢(Fin k → Space, ℂ), HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ U → ∫ y, f y * h y = 0) :
    ∀ x ∈ U, h x = 0 :=
  eq_zero_of_integral_mul_schwartz_eq_zero hU hh hint

example {k : ℕ} {U : Set (Fin k → Space)}
    (hU : IsOpen U) (i : Fin k) (μ : Fin 4)
    {g g' : (Fin k → Space) → ℂ} (hg : ContDiffOn ℝ 1 g U) (hg' : ContinuousOn g' U)
    (hsmear : ∀ f : 𝓢(Fin k → Space, ℂ), HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ U →
      ∫ y, f y * g' y = -∫ y, partialDeriv (Deriv.step i μ) f y * g y)
    {x : Fin k → Space} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ => g (Function.update x i (x i + t • EuclideanSpace.single μ 1))) (g' x) 0 :=
  hasDerivAt_of_smeared_derivative_open hU i μ hg hg' hsmear hx

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Points V} {μ : Fin 4} {v dv : V}
    (hsmooth_v : ∀ k (i : Fin k) (u : Fin k → V),
      ContDiffOn ℝ 1 (fun y => G k y (Function.update u i v)) {y | Function.Injective y})
    (hcont_dv : ∀ k (i : Fin k) (u : Fin k → V),
      ContinuousOn (fun y => G k y (Function.update u i dv)) {y | Function.Injective y})
    (hsmear : ∀ k (i : Fin k) (u : Fin k → V) (f : 𝓢(Fin k → Space, ℂ)),
      HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ {y | Function.Injective y} →
      ∫ y, f y * G k y (Function.update u i dv) =
        -∫ y, partialDeriv (Deriv.step i μ) f y * G k y (Function.update u i v)) :
    Deriv.IsDerivative G μ v dv :=
  isDerivative_of_smeared_derivative hsmooth_v hcont_dv hsmear

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {G : Points V} (E : Euclidean o G)
    (d : Fin 4 → V →ₗ[ℂ] V) (hpar : ∀ μ v, o.par (d μ v) = d μ (o.par v))
    (hsmear : ∀ μ k (i : Fin k) (u : Fin k → V) (f : 𝓢(Fin k → Space, ℂ)),
      HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ ordered k →
      ∫ y, f y * G k y (Function.update u i (d μ (u i))) =
        -∫ y, partialDeriv (Deriv.step i μ) f y * G k y u) :
    ∀ μ v, Deriv.IsDerivative G μ v (d μ v) :=
  isDerivative_of_ordered_smeared_derivative E d hpar hsmear

end ExactClausesClient
