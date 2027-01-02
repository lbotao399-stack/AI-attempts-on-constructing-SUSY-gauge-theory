import LiteralPatch.Paired

/-! A stored positive internal edge reaches the registered next endpoint. The length-L connector ends at the identical lifted sample label over the adjacent coarse root even across a period. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualNativeSignedPathStokes948
variable {N M : ℕ+} {step : ActualOrdinaryHistoryStep} {hNM : N.val = step.L*M.val}
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "L" => actualOldNativeT0Lift432 step.L step.J
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order z δF δQ Cn

theorem commute {n : ℕ} [NeZero n] (x : Site n) (p q : List Step) :
    endSigned (endSigned x p) q = endSigned (endSigned x q) p := by
  have s (z : Site n) (t : Step) (b : List Step) :
      endSigned (stepEnd z t) b = stepEnd (endSigned z b) t := by
    induction b generalizing z with
    | nil => rfl
    | cons i b ih => rw [endSigned,signed_step_comm,endSigned,ih]
  induction p generalizing x with
  | nil => rfl
  | cons t p ih => rw [endSigned,ih,s,endSigned]

theorem edge {n : ℕ} [NeZero n] (x : Site n) (z : LiftVector) (i : Fin 4) :
    endSigned x (canonicalRoute (z+actualOldRawPatchUnit432 i)) =
      advance (endSigned x (canonicalRoute z)) i := by
  rw [SignedRows.composed_site]
  suffices canonicalRoute (actualOldRawPatchUnit432 i) = [.inl i] by rw [this]; rfl
  fin_cases i <;> decide

theorem internal (y : Site M.val) (e : ActualOldRawPatchEdge432 L) :
    (G).site y ((G).edgeEnd y e) =
      advance ((G).site y ((G).edgeStart y e)) ((G).edgeAxis y e) := by
  change endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (L e.val.2.1)) = _
  rw [e.property,edge]
  rfl

theorem sample (e : Link M.val) (b : B) :
    endSigned ((G).site e.1 ((G).sampleLeft e b)) (List.replicate (G).L (.inl e.2)) =
      (G).site (advance e.1 e.2) ((G).sampleRight e b) := by
  change endSigned (endSigned (fineCenter step.L step.hL hNM e.1)
      (canonicalRoute (L b.val))) (List.replicate step.L (.inl e.2)) =
    endSigned (fineCenter step.L step.hL hNM (advance e.1 e.2)) (canonicalRoute (L b.val))
  rw [commute,← ActualReplicaStraight851.straightEnd,fineCenterStraightEnd]

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.commute
#print axioms XuGap.LiteralPatch.edge
#print axioms XuGap.LiteralPatch.internal
#print axioms XuGap.LiteralPatch.sample
