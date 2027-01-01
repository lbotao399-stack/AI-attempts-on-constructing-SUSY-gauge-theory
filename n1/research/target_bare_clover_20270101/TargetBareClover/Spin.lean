import TargetBareClover.Strength

/-! Transport the rooted clover at the spinor's site. The spin index is a row for a turn and a column for the adjoint. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Matrix

theorem factor {M : Mat} {U V : Links} (g : PulledBack M U V)
    {i j k l : Fin 4} {p q : Bool} (h : column M i k p) (r : column M j l q)
    (c : Fin 4 → ℂ) :
    (∑ a, clover V i j a • ∑ b, c b • bareGluino (0,b,a)) =
    ∑ b, (((M k i * M l j : ℤ) : ℂ) * c b) • evaluate U (strength k l b) := by
  simp only [read_strength,Finset.smul_sum,smul_smul,clover_pull g h r]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_right_comm]

theorem as_columns {M : Mat} {i j k l : Fin 4} {p q : Bool}
    (h : column M i k p) (r : column M j l q) (U : Links) (c : Fin 4 → ℂ) :
    (∑ x, ∑ y, ∑ b, (((M x i * M y j : ℤ) : ℂ) * c b) •
      evaluate U (strength x y b)) =
    ∑ b, (((M k i * M l j : ℤ) : ℂ) * c b) • evaluate U (strength k l b) := by
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · intro y _ hy
      simp [col_tail r y hy]
    · simp
  · intro x _ hx
    simp [col_tail h x hx]
  · simp

theorem turn_strength {M : Mat} (hm : Columns M) {U V : Links} (g : PulledBack M U V)
    (S : Spin) (i j α : Fin 4) :
    turnGluinos M S (evaluate V (strength i j α)) =
    ∑ x, ∑ y, ∑ b, (((M x i * M y j : ℤ) : ℂ) * S α b) •
      evaluate U (strength x y b) := by
  obtain ⟨k,p,h⟩ := select hm i
  obtain ⟨l,q,r⟩ := select hm j
  rw [as_columns h r U (S α),read_strength]
  simp only [map_sum,map_smul,BareTurned.gluino,Matrix.mulVec_zero]
  exact factor g h r (S α)

theorem reflect_column (i : Fin 4) : ∃ p, column flipMatrix i i p := by
  refine ⟨decide (i ≠ 3),?_⟩
  unfold column
  funext j
  by_cases hj : j = i
  · subst j
    by_cases h : i = 3 <;> simp [flipMatrix, Matrix.col,h,displacement]
  · cases decide (i ≠ 3) <;> simp [flipMatrix,Matrix.col,hj,displacement]

theorem reflect_strength {τ : Gluinos →ₛₗ[starRingEnd ℂ] Gluinos} (ht : IsAdjoint τ)
    {U V : Links} (g : PulledBack flipMatrix U V) (i j α : Fin 4) :
    τ (evaluate V (strength i j α)) =
    ∑ b, (((flipMatrix i i * flipMatrix j j : ℤ) : ℂ) * -(chargeConj * gamma 3) b α) •
      evaluate U (strength i j b) := by
  obtain ⟨_,h⟩ := reflect_column i
  obtain ⟨_,r⟩ := reflect_column j
  rw [read_strength]
  simp only [map_sum,map_smulₛₗ,clover_real,ht.gluino,Matrix.mulVec_zero]
  exact factor g h r (fun b => -(chargeConj * gamma 3) b α)

end
end TargetBareClover

#print axioms TargetBareClover.factor
#print axioms TargetBareClover.as_columns
#print axioms TargetBareClover.turn_strength
#print axioms TargetBareClover.reflect_column
#print axioms TargetBareClover.reflect_strength
