import ExactContacts.CompareLimits

/-!
# Identical limits on every common admissible selection, with no bound supplied separately
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

theorem grid_limits :
    ∃ K : ℕ, 0 < K ∧
    ∀ {P : Programme} (X : Xi.Auxiliary P) {Y : Type} {l : Filter Y}
      (i N d : Y → ℕ), Tendsto N l atTop →
      (∀ᶠ y in l, 2*X.d ≤ P.tr.side (i y) ∧
        P.tr.β (i y) (N y) ≤ (X.size (N y):ℝ)^2 ∧ K*(X.size (N y))^4 ≤ d y) →
      ∀ A : GoT.Test → GoT.Test → ℂ,
      (∀ f g : GoT.Test, SepP X.d [f,g] →
        Tendsto (fun y => X.pair (i y) (N y) f g) l (𝓝 (A f g))) ↔
      (∀ f g : GoT.Test, SepP X.d [f,g] →
        Tendsto (fun y => finitePair X (i y) (N y) f g (d y)) l (𝓝 (A f g))) := by
  obtain ⟨K,k,u⟩ := uniform_grid (q:=1/2) (by norm_num) le_rfl
  refine ⟨K,k,?_⟩
  intro P X Y l i N d h e A
  have f₀ : X.f ≠ 0 := by intro w; simpa [w] using X.f_int
  have g₀ : X.g ≠ 0 := by intro w; simpa [w] using X.g_int
  let T := {x : GoT.Test × GoT.Test // SepP X.d [x.1,x.2]}
  let x₀ : T := ⟨(X.f,X.g),X.sep⟩
  let a := fun y (x : T) => X.pair (i y) (N y) x.val.1 x.val.2
  let b := fun y (x : T) => finitePair X (i y) (N y) x.val.1 x.val.2 (d y)
  let r := fun y => 4*(1/2:ℝ)^((X.size (N y))^4)
  have t : Tendsto r l (𝓝 0) := by
    have s := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp ((Radial.volume_tends X).comp h)
    simpa only [Function.comp_def,mul_zero] using s.const_mul 4
  have w : ∀ᶠ y in l, ∀ x : T,
      ‖b y x-a y x‖ ≤ r y*(sizeBound x.val.1 x.val.2*‖a y x₀‖) := by
    filter_upwards [e,h.eventually (u (original_profiles X) f₀ g₀)] with y z j
    exact fun x => j (i y) z.1 z.2.1 0 (d y) z.2.2 _ _ x.property
  have g := reference_limits (F:=fun x : T => A x.val.1 x.val.2)
    x₀ t (.of_forall fun y => by unfold r; positivity)
    (fun x => size_nonneg x.val.1 x.val.2) w
  constructor
  · exact fun v f g' s => g.mp (fun x => v _ _ x.property) ⟨(f,g'),s⟩
  exact fun v f g' s => g.mpr (fun x => v _ _ x.property) ⟨(f,g'),s⟩

end ExactContacts.Sampling
