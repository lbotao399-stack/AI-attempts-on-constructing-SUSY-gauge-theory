import OriginalActualPathMatrixWickRead851
import OriginalActualThreeListCompleteWick851
import OriginalActualFinitePayloadAllTargetsBound851

/-! Literal physical PathMatrix all-assignment price before the
final signed exterior sum. A valid SlotChoice determines one Wick
record; acceptance has no independent path. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
  XuGap.ActualThreeListCompleteWick851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickGeneratedBase851
open scoped BigOperators
variable {K Out:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)

local instance openOccurrenceFinite (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite (i:Fin n)(j:K):Fintype (C.Path (key i) j):=
  C.finite (key i) j

def actualWeightedPathAssignmentPreSum432 (h:ℝ):ℝ:=
  ∑d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i,
    ∑out:Finset Out,‖generatedActualPayload (openCoefficient key O)
      (fun i j=>pairCoefficient key C i (key j)) (fun _ p=>p.1) h out d‖

theorem actualWeightedPathAssignmentPreSum_cap432 (h s b:ℝ)(hh:0<h)(hb:0<b)
    (hO:PathRow O s)(hC:PathRow C b)
    (hOw:weightGEOne O)(hCw:weightGEOne C):
    actualWeightedPathAssignmentPreSum432 key O C h≤
      (s+2*(Real.sqrt b/h))^n:=by
  unfold actualWeightedPathAssignmentPreSum432
  apply actualOriginalFinitePayloadAllTargetsBound
    (openCoefficient key O) (fun i j=>pairCoefficient key C i (key j))
      (fun _ p=>p.1) (openWeight key O) (fun i j=>pairWeight key C i (key j)) h b s hh hb
  · intro i p
    exact le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) p.1 p.2)
  · intro i j p
    exact le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) (key j) p)
  · intro i
    rw [openWeightSum]
    exact hO (key i)
  · intro i
    exact (actualFullTargetRestrictedSum key (pairWeight key C)
      (fun i j p=>mul_nonneg (norm_nonneg _) (C.weight_nonneg (key i) j p)) i).trans
      (by rw [pairWeightSum]; exact hC (key i))

end Step17Source.Occupied.Marked
