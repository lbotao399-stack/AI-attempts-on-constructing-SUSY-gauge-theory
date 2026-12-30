import AmTotal
import AmPairing

/-!
# Norm comparison on a dense family of local vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem norm_pair (s : Seed T)
    (l : ∀ X ∈ localPoly T, ∀ Y ∈ localPoly T, IsAdj X Y →
        ‖(proj T (Y T.Ω) : T.H)‖ = ‖(proj T (X T.Ω) : T.H)‖)
    {b d : T.H} (p : Paired T b d) : ‖d‖ ≤ ‖b‖ := by
  have m : IsClosed {v : T.H | ‖⟪d,v⟫_ℂ‖ ≤ ‖v‖ * ‖b‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have k : ‖⟪d,d⟫_ℂ‖ ≤ ‖d‖ * ‖b‖ := by
    refine (m.closure_subset_iff.mpr ?_) (s.total d)
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨X,h,rfl⟩ := (vector_iff _).mp hv
    obtain ⟨Y,j,e⟩ := dual s h
    change ‖⟪d,(X T.Ω : T.H)⟫_ℂ‖ ≤ ‖(X T.Ω : T.H)‖ * ‖b‖
    rw [p.2.2 X h Y j e,← proj_test p.1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [l X h Y j e]
    exact mul_le_mul_of_nonneg_right (proj_norm _) (norm_nonneg _)
  by_cases z : d = 0
  · simp [z]
  rw [inner_self_eq_norm_sq_to_K] at k
  simp [pow_two] at k
  exact le_of_mul_le_mul_left k (norm_pos_iff.mpr z)

#print axioms MixedVacuum.norm_pair
end MixedVacuum
