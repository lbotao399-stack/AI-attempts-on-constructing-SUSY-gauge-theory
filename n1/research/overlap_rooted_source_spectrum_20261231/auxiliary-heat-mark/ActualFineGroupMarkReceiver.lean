import ActualProjectedHeatMark
import ActualLinkMarkCost
import ActualSupportLocalTurn

/-! A literal one-fine-link group displacement controls both original
native heat tensors. The owner WilsonWeight provides admitted endpoint
regularity; it is not replaced by an invented reference law. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix
open scoped Matrix.Norms.L2Operator
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
variable {N:ℕ+}

theorem literal_fine_group_mark (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (g:SU2)
    (a:Component N) (ha:a.1=e.1) (hU:wilsonWeight β c U≠0)
    (hV:wilsonWeight β c (turnFine U e g)≠0)
    {u:ℝ} (hu:0≤u) :
    let V:=turnFine U e g
    let C:=8*HMarkConstant*tensorMarkCost u*linkCost g
    rootCost localRate a (reindexOp N (targetCut N) (linkedCreator V u)-
      reindexOp N (targetCut N) (linkedCreator U u))≤C ∧
    rootCost localRate a (reindexOp N (targetCut N) (linkedRemover V u)-
      reindexOp N (targetCut N) (linkedRemover U u))≤C := by
  let V:=turnFine U e g
  have hUR := (wilsonFamily N β hc).regular U hU
  have hVR := (wilsonFamily N β hc).regular V hV
  have hmark := literal_fine_tensor_H_mark U e g a ha hUR hVR hu
  have hnorm : ‖actualH (targetCut N) (fermionLinks V)-actualH (targetCut N) (fermionLinks U)‖≤8*linkCost g := by
    unfold V turnFine
    rw [first_left_change]
    exact actual_H_mark_cost (targetCut N) (fermionLinks U) e g
  have hC := mul_nonneg HMarkConstant_nonneg (tensorMarkCost_nonneg hu)
  have h3 := mul_le_mul_of_nonneg_left hnorm hC
  have he : HMarkConstant*tensorMarkCost u*(8*linkCost g)=8*HMarkConstant*tensorMarkCost u*linkCost g := by ring
  rw [he] at h3
  exact ⟨hmark.1.trans h3,hmark.2.trans h3⟩

#print axioms literal_fine_group_mark
end Step18Aux.LocalHeat.Mark
