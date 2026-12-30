import ToVIInput

/-! Distinct Euclidean times hold almost everywhere for joint Lebesgue smears. -/
noncomputable section
open Set Filter Topology MeasureTheory
open GoT
namespace OSInsertion

theorem distinct_time {n : ℕ} :
    ∀ᵐ x : Fin n → E4, Function.Injective (fun i => x i 0) := by
  letI : (volume : Measure (Fin n → E4)).IsAddHaarMeasure := {}
  have pair (i j : Fin n) : ∀ᵐ x : Fin n → E4, x i 0 = x j 0 → i = j := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    let S : Submodule ℝ (Fin n → E4) :=
      { carrier := {x | x i 0 = x j 0}
        zero_mem' := rfl
        add_mem' := fun {_ _} h k => congrArg₂ (· + ·) h k
        smul_mem' := fun c _ h => congrArg (c * ·) h }
    have s : S ≠ ⊤ := by
      let y : Fin n → E4 := fun k => if k = i then EuclideanSpace.single 0 1 else 0
      intro h
      have g : y ∈ S := h.symm ▸ Submodule.mem_top
      change y i 0 = y j 0 at g
      simp [y,Ne.symm e] at g
    have a : ∀ᵐ x : Fin n → E4, x ∉ S :=
      ae_iff.mpr (by simpa only [not_not] using Measure.addHaar_submodule (volume : Measure (Fin n → E4)) S s)
    exact a.mono fun _ h g => (h g).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (pair i)] with x hx
  exact fun {i j} => hx i j

#print axioms OSInsertion.distinct_time
end OSInsertion
