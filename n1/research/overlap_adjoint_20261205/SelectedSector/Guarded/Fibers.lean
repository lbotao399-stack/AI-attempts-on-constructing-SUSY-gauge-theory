import Guarded.Distinct

/-! Group branches by the set of distinct representatives outside the already charged coordinates. A fiber has absolute mass at most one and vanishes off its simultaneous tail event. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
variable [DecidableEq J] (old : Finset J)

def fresh (b : picks g) := edges g b \ old

theorem available (b : picks g) : fresh g old b ⊆ guards g \ old :=
  fun _ h => Finset.mem_sdiff.mpr ⟨covered g b (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩

def fiber (U : Finset J) := Finset.univ.filter (fun b : picks g => fresh g old b = U)

def mass (U : Finset J) := ∑ b ∈ fiber g old U, weight blocked g inner rare x b

include hi hr inside in
theorem mass_unit (U : Finset J) : mass blocked g inner rare x old U ∈ Set.Icc (0:ℝ) 1 := by
  have nn := weight_nonneg blocked g inner rare x hi hr
  exact ⟨Finset.sum_nonneg fun _ _ => nn _,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => nn _).trans_eq
      (weight_total blocked g inner rare x inside)⟩

include inside in
theorem masses : (∑ U ∈ (guards g \ old).powerset, mass blocked g inner rare x old U) = 1 := by
  have e : ∀ b ∈ Finset.univ, fresh g old b ∈ (guards g \ old).powerset :=
    fun b _ => Finset.mem_powerset.mpr (available g old b)
  exact (Finset.sum_fiberwise_of_maps_to e _).trans (weight_total blocked g inner rare x inside)

theorem mass_event {E : J → Prop} (vanish : ∀ j, ¬ E j → rare j x = 1)
    (U : Finset J) (nz : mass blocked g inner rare x old U ≠ 0) : ∀ j ∈ U, E j := by
  obtain ⟨b,hb,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  rw [← (Finset.mem_filter.mp hb).2]
  exact fun j hj => simultaneous blocked g inner rare x vanish b h j (Finset.mem_sdiff.mp hj).1

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (v : M)

include hi hr in
theorem fiber_norm (U : Finset J) :
    ∑ b ∈ fiber g old U, ‖part blocked g inner rare x v b‖ =
      mass blocked g inner rare x old U * ‖v‖ := by
  simp only [part_norm blocked g inner rare x hi hr,← Finset.sum_mul,mass]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.fresh
#print axioms XuGap.Guarded.available
#print axioms XuGap.Guarded.fiber
#print axioms XuGap.Guarded.mass
#print axioms XuGap.Guarded.mass_unit
#print axioms XuGap.Guarded.masses
#print axioms XuGap.Guarded.mass_event
#print axioms XuGap.Guarded.fiber_norm
