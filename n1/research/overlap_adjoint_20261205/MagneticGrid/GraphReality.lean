import MatrixBand

/-!
# Charge conjugation of a projected graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule
open scoped ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 (Op)
variable {n : ℕ}

theorem field_anti (u v : Fields n) :
    ⟪gridJ physicalJ u,gridJ physicalJ v⟫_ℂ = conj ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [gridJ_apply,gridJ_apply,inner_neg_left,inner_neg_right,neg_neg,physicalJ_anti]
  rfl

theorem field_square (u : Fields n) : gridJ physicalJ (gridJ physicalJ u) = -u := by
  apply PiLp.ext
  intro x
  rw [gridJ_apply,gridJ_apply]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [physicalJ_apply]


theorem field_sub (u v : Fields n) : gridJ physicalJ (u-v) =
    gridJ physicalJ u - gridJ physicalJ v := by
  apply PiLp.ext
  intro x
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [gridJ_apply,physicalJ_apply] <;> abel

theorem paired_orthogonal (S : Submodule ℂ (Fields n))
    (stable : ∀ u ∈ S, gridJ physicalJ u ∈ S) (v : Fields n) (hv : v ∈ Sᗮ) :
    gridJ physicalJ v ∈ Sᗮ := by
  rw [mem_orthogonal] at hv ⊢
  intro x hx
  have h := field_anti (gridJ physicalJ x) v
  rw [field_square,inner_neg_left,hv _ (stable x hx),map_zero,neg_eq_zero] at h
  exact h

theorem paired_projection (S : Submodule ℂ (Fields n))
    (stable : ∀ u ∈ S, gridJ physicalJ u ∈ S) (v : Fields n) :
    (S.orthogonalProjection (gridJ physicalJ v) : Fields n) =
    gridJ physicalJ (S.orthogonalProjection v : Fields n) := by
  apply eq_orthogonalProjection_of_mem_orthogonal (stable _ (S.orthogonalProjection v).property)
  rw [←field_sub]
  exact paired_orthogonal S stable _ (sub_orthogonalProjection_mem_orthogonal _)

theorem graph_reality (F T : Op n)
    (proj : ∀ v, ((occupied F).orthogonalProjection v : Fields n) = onFields F v)
    (ran : occupied F = LinearMap.range (onFields T))
    (comm : ∀ x, onFields T (gridJ physicalJ x) = gridJ physicalJ (onFields T x))
    (v : Fields n) : onFields F (gridJ physicalJ v) = gridJ physicalJ (onFields F v) := by
  rw [←proj,←proj]
  apply paired_projection
  rw [ran]
  rintro _ ⟨x,rfl⟩
  exact ⟨gridJ physicalJ x,comm x⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.field_anti
#print axioms XuGap.MagneticGrid.field_square
#print axioms XuGap.MagneticGrid.field_sub
#print axioms XuGap.MagneticGrid.paired_orthogonal
#print axioms XuGap.MagneticGrid.paired_projection
#print axioms XuGap.MagneticGrid.graph_reality
