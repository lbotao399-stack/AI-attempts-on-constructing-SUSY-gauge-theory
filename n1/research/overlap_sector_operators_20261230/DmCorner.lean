import DmEquiv

/-!
# The same order interval on the invariant space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ} {B C : T.H →L[ℂ] T.H}


theorem compressed (s : Seed T) (h : Single T B) (k : Interval T B c) :
    Interval T (VacuumCorner.restrict T B) c := by
  refine ⟨?_,(restrict_norm T B).trans k.2.1,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪B (proj T w : T.H),v⟫_ℂ = ⟪w,B (proj T v : T.H)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,k.1,← proj_adj,move_proj s h]
  · intro v
    change 0 ≤ (⟪v,B (proj T v : T.H)⟫_ℂ).re ∧
      (⟪v,B (proj T v : T.H)⟫_ℂ).re ≤ c * ‖v‖ ^ 2
    rw [← proj_test (sent s h (fixed_proj v)) v]
    have l := k.2.2 (proj T v)
    exact ⟨l.1,l.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (proj_norm v) 2) ((norm_nonneg B).trans k.2.1))⟩

theorem entries (s : Seed T) (h : Single T B) (v : T.H) :
    ⟪(T.Ω : T.H),B (proj T v : T.H)⟫_ℂ = ⟪(T.Ω : T.H),B v⟫_ℂ := by
  rw [move_proj s h,test_proj (T := T) (u := T.Ω) s.vacuum_trans]

#print axioms DominatedState.compressed
#print axioms DominatedState.entries
end DominatedState
