import FdBuildClaim
import FdDomainEnd
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Represent the scalar ket columns on the full Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem riesz_column (a : T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ)
    (h : ∃ C : ℝ, ∀ w, ‖a w‖ ≤ C * ‖(w : T.H)‖) :
    ∃ y : T.H, ∀ w : T.U.smooth, a w = ⟪(w : T.H),y⟫_ℂ := by
  obtain ⟨C,d⟩ := h
  let f : T.U.smooth →ₗ[ℂ] ℂ :=
    { toFun := fun w => conj (a w)
      map_add' := by
        intro u v
        rw [map_add,map_add]
      map_smul' := by
        intro c w
        simp only [map_smulₛₗ,smul_eq_mul,map_mul,RingHom.id_apply,starRingEnd_self_apply] }
  let l : T.U.smooth →L[ℂ] ℂ := f.mkContinuous C (fun w => by
    change ‖conj (a w)‖ ≤ C * ‖(w : T.H)‖
    simpa using d w)
  obtain ⟨g,e,-⟩ := exists_extension_norm_eq T.U.smooth l
  refine ⟨(InnerProductSpace.toDual ℂ T.H).symm g,fun w => ?_⟩
  rw [← inner_conj_symm,InnerProductSpace.toDual_symm_apply,e]
  change a w = conj (conj (a w))
  simp

theorem hilbert_columns {b : MatrixForm T} (d : ColumnBound T b) :
    ∃ A : T.L → Test → T.U.smooth → T.H,
      ∀ V f v w, b V f v w = ⟪(w : T.H),A V f v⟫_ℂ := by
  choose A h using fun V f v => riesz_column (b V f v) (d V f v)
  exact ⟨A,h⟩

theorem column_bound {b : MatrixForm T} (s : ScalarBound T b) : ColumnBound T b := by
  intro V f v
  obtain ⟨N,C,S,-,d⟩ := s V
  exact ⟨_,d f v⟩

#print axioms FieldReconstruction.riesz_column
#print axioms FieldReconstruction.hilbert_columns
#print axioms FieldReconstruction.column_bound
end FieldReconstruction
