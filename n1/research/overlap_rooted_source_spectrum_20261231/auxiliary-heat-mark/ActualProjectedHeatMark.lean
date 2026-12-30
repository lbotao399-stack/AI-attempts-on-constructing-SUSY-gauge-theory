import ActualAbsMark
import ActualHeatDuhamel
import ActualFineMarkHRoot
import ActualFineHeatLocalReceiver

/-! The exact one-fine-link mark (difference) in both actual tensors
of Heat §1, with volume-independent two-root-leg suppression.
Both endpoints must be admitted; no assertion of regularity on a
whole flag or repair path is made. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Mark
open Paper Matrix YM.CF
open scoped BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def heatMarkCost (u:ℝ) : ℝ :=
  2*u*localCost^2*Real.exp (-u/2)*AbsDiffCost

def projectedMarkCost (u:ℝ) : ℝ :=
  Prefactor*heatMarkCost u+PiDiffCost*(localCost*Real.exp (-u/2))

def tensorMarkCost (u:ℝ) : ℝ := 12*projectedMarkCost u

theorem heatMarkCost_nonneg {u:ℝ} (hu:0≤u) : 0≤heatMarkCost u := by
  unfold heatMarkCost
  positivity [AbsDiffCost_nonneg]

theorem projectedMarkCost_nonneg {u:ℝ} (hu:0≤u) : 0≤projectedMarkCost u := by
  unfold projectedMarkCost
  have hp := zero_le_one.trans Prefactor_ge_one
  positivity [heatMarkCost_nonneg hu,PiDiffCost_nonneg,localCost_nonneg,hp]

theorem tensorMarkCost_nonneg {u:ℝ} (hu:0≤u) : 0≤tensorMarkCost u := by
  unfold tensorMarkCost; positivity [projectedMarkCost_nonneg hu]

theorem heat_mark_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    {u:ℝ} (hu:0≤u) (a:Component N) :
    rootCost localRate a (damping cut U u-damping cut V u) ≤
      heatMarkCost u*rootCost localRate a (actualH cut U-actualH cut V) := by
  apply (duhamel_mark_root cut U V hU hV hu a).trans
  apply (mul_le_mul_of_nonneg_left (actual_Abs_diff_root cut U V hU hV a) (by positivity)).trans
  unfold heatMarkCost
  ring_nf
  exact le_rfl

theorem Pi_cols_local (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    ColBound localRate Prefactor (actualPi cut U) := by
  have hc := row_to_col (row_mono_rate localRate_le_sigma (Pi_row_bound cut U h))
    (actual_safe cut U h).projection.isSelfAdjoint
  intro p; exact (hc p).trans (by unfold Prefactor; linarith)

theorem Q_cols_local (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) :
    ColBound localRate Prefactor (actualQ cut U) := by
  have hQ : IsSelfAdjoint (actualQ cut U) := by
    unfold actualQ
    change star (1-actualPi cut U)=1-actualPi cut U
    have hPi : IsSelfAdjoint (actualPi cut U) := (actual_safe cut U h).projection.isSelfAdjoint
    rw [star_sub,star_one,hPi.star_eq]
  exact row_to_col (row_mono_rate localRate_le_sigma (Q_row_bound cut U h)) hQ

theorem Q_difference_root (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    (a:Component N) :
    rootCost localRate a (actualQ cut U-actualQ cut V)≤
      PiDiffCost*rootCost localRate a (actualH cut U-actualH cut V) := by
  have he : actualQ cut U-actualQ cut V=(-1:ℝ)•(actualPi cut U-actualPi cut V) := by unfold actualQ; module
  rw [he,root_smul,show |(-1:ℝ)|=1 by norm_num,one_mul]
  exact actual_Pi_diff_root cut U V hU hV a

theorem projected_mark_bound (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    {u:ℝ} (hu:0≤u) (a:Component N)
    (P Q:FieldOp N) (hP:ColBound localRate Prefactor P)
    (hPQ:rootCost localRate a (P-Q)≤PiDiffCost*rootCost localRate a (actualH cut U-actualH cut V)) :
    rootCost localRate a (P*damping cut U u-Q*damping cut V u) ≤
      projectedMarkCost u*rootCost localRate a (actualH cut U-actualH cut V) := by
  let X:=damping cut U u
  let Y:=damping cut V u
  have he : P*X-Q*Y=P*(X-Y)+(P-Q)*Y := by noncomm_ring
  change rootCost localRate a (P*X-Q*Y)≤_
  rw [he]
  have h1:=root_mul_left localRate_pos.le a (X-Y) hP
  have h2:=root_mul_right localRate_pos.le a (P-Q) (actual_damping_weighted_rows cut V hV hu).1
  have h3:=h1.trans (mul_le_mul_of_nonneg_left (heat_mark_root cut U V hU hV hu a) (zero_le_one.trans Prefactor_ge_one))
  have h4:=h2.trans (mul_le_mul_of_nonneg_right hPQ (mul_nonneg localCost_nonneg (Real.exp_nonneg _)))
  apply ((root_add _ a _ _).trans (add_le_add h3 h4)).trans
  unfold projectedMarkCost
  ring_nf
  exact le_rfl

theorem actual_projected_marks (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    {u:ℝ} (hu:0≤u) (a:Component N) :
    rootCost localRate a (plusDamping cut U u-plusDamping cut V u)≤
      projectedMarkCost u*rootCost localRate a (actualH cut U-actualH cut V) ∧
    rootCost localRate a (minusDamping cut U u-minusDamping cut V u)≤
      projectedMarkCost u*rootCost localRate a (actualH cut U-actualH cut V) := by
  exact ⟨projected_mark_bound cut U V hU hV hu a _ _ (Pi_cols_local cut U hU)
      (actual_Pi_diff_root cut U V hU hV a),
    projected_mark_bound cut U V hU hV hu a _ _ (Q_cols_local cut U hU)
      (Q_difference_root cut U V hU hV a)⟩

theorem actual_tensor_marks (cut:Paper.Lattice N) (U V:GaugeField N) (hU:Regular U) (hV:Regular V)
    {u:ℝ} (hu:0≤u) (a:Component N) :
    rootCost localRate a (creationTensor cut U u-creationTensor cut V u)≤
      tensorMarkCost u*rootCost localRate a (actualH cut U-actualH cut V) ∧
    rootCost localRate a (removalTensor cut U u-removalTensor cut V u)≤
      tensorMarkCost u*rootCost localRate a (actualH cut U-actualH cut V) := by
  have hh:=actual_projected_marks cut U V hU hV hu a
  constructor
  · unfold creationTensor
    rw [←sub_mul]
    apply (root_mul_right localRate_pos.le a _ (pairingJ_row _)).trans
    apply (mul_le_mul_of_nonneg_right hh.2 (by norm_num)).trans
    unfold tensorMarkCost
    ring_nf
    exact le_rfl
  · unfold removalTensor
    rw [←star_sub,root_star,←sub_mul]
    apply (root_mul_right localRate_pos.le a _ (pairingJ_row _)).trans
    apply (mul_le_mul_of_nonneg_right hh.1 (by norm_num)).trans
    unfold tensorMarkCost
    ring_nf
    exact le_rfl

open Step17Source.Occupied.Native Step17Source.Occupied.Reindex

/-- Actual source receiver, not an abstract chosen kernel. Each of the
two literal native D_u excitation tensors is compared on the same
doubled fine field and its one-link-turned copy, using the identical AP
seam and physical component chart. The bound is proportional to the
actual Wilson H operator displacement. -/
theorem literal_fine_tensor_H_mark (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (g:SU2)
    (a:Component N) (ha:a.1=e.1)
    (hU:Regular (fermionLinks U))
    (hV:Regular (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e)))))
    {u:ℝ} (hu:0≤u) :
    let V:=Function.update U (fineFirst e) (g*U (fineFirst e))
    let C:=HMarkConstant*tensorMarkCost u*‖actualH (targetCut N) (fermionLinks V)-actualH (targetCut N) (fermionLinks U)‖
    rootCost localRate a (reindexOp N (targetCut N) (linkedCreator V u)-
      reindexOp N (targetCut N) (linkedCreator U u))≤C ∧
    rootCost localRate a (reindexOp N (targetCut N) (linkedRemover V u)-
      reindexOp N (targetCut N) (linkedRemover U u))≤C := by
  dsimp only
  rw [linkedCreator_reindex,linkedCreator_reindex,linkedRemover_reindex,linkedRemover_reindex]
  have hH:=fine_first_H_root (targetCut N) U e g a ha hU hV
  have ht:=actual_tensor_marks (targetCut N) _ _ hV hU hu a
  have hc : tensorMarkCost u*(HMarkConstant*‖actualH (targetCut N) (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e))))-actualH (targetCut N) (fermionLinks U)‖)=
      HMarkConstant*tensorMarkCost u*‖actualH (targetCut N) (fermionLinks (Function.update U (fineFirst e) (g*U (fineFirst e))))-actualH (targetCut N) (fermionLinks U)‖ := by ring
  rw [←hc]
  exact ⟨ht.1.trans (mul_le_mul_of_nonneg_left hH (tensorMarkCost_nonneg hu)),
    ht.2.trans (mul_le_mul_of_nonneg_left hH (tensorMarkCost_nonneg hu))⟩

#print axioms heat_mark_root
#print axioms actual_projected_marks
#print axioms actual_tensor_marks
#print axioms literal_fine_tensor_H_mark
end Step18Aux.LocalHeat.Mark
