import TargetThinGluino.Offsets

/-! Only the gluino letters contribute to the offset set. No restriction on gauge covariance or on the number of seam crossings is used. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction BareReading

theorem live_finite (v : Bare) : ∃ S, liveIn v.val S := by
  classical
  refine Algebra.adjoin_induction (R := ℂ) (s := letters)
    (p := fun f _ => ∃ S, liveIn f S) ?_ ?_ ?_ ?_ v.property
  · rintro f (⟨e, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨∅, live_scalar _⟩
    · exact ⟨_, live_letter q⟩
  · intro r
    exact ⟨∅, live_scalar (fun _ => r)⟩
  · rintro a b _ _ ⟨S, u⟩ ⟨T, v'⟩
    refine ⟨S ∪ T, ?_⟩
    intro k x U i h j hj hj'
    have l := u k x U i (fun q hq => h q (Finset.mem_union_left T hq)) j hj hj'
    have r := v' k x U i (fun q hq => h q (Finset.mem_union_right S hq)) j hj hj'
    simp only [Pi.add_apply, map_add, l, r]
  · rintro a b _ _ ⟨S, u⟩ ⟨T, v'⟩
    refine ⟨S ∪ T, ?_⟩
    intro k x U i h j hj hj'
    have l := u k x U i (fun q hq => h q (Finset.mem_union_left T hq)) j hj hj'
    have r := v' k x U i (fun q hq => h q (Finset.mem_union_right S hq)) j hj hj'
    simp only [Pi.mul_apply, map_mul, l, r]

theorem live_at (v : Bare) : ∃ S, ∀ (k : ℕ+) (x : Lattice k) (i : Component k), avoids S x i →
    ∀ U, absent i (bareField x U v) := by
  obtain ⟨S, h⟩ := live_finite v
  exact ⟨S, fun k x i a U => h k x U i a⟩

end
end TargetThinGluino

#print axioms TargetThinGluino.live_finite
#print axioms TargetThinGluino.live_at
