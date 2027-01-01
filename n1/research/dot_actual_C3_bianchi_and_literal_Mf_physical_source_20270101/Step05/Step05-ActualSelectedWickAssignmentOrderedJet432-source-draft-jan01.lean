import Step05ActualSlotJetProductDerivative432
import Step05ActualSelectedWickAssignmentScalarFactor432

/-! Literal one actual matched assignment directional derivative
in original numerical path scalar product. Canonical sign and
discrete valid matching fixed on the selected smooth chart. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualSignedWickAssignmentRead851
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}{P:∀i:Fin n,Fin n→Type}
variable {Mark:Type*}
variable (target:∀i,O i→Out)
variable (t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i)

def actualSelectedWickAssignedJetRead432 (F:Fin n→List Mark→ℝ→ℂ)
    (out:Finset Out)(l:List Mark)(s:ℝ):ℂ:=
  actualSelectedWickConstant432 target t d out*actualOrderedSlotProductJet432 F l s

theorem actualSelectedWickAssignedJetEmpty432
    (F:Fin n→List Mark→ℝ→ℂ)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(h:ℝ)(out:Finset Out)(s:ℝ)
    (hF:∀i,F i [] s=actualAssignedCoeff a c h i (d i)):
    actualSelectedWickAssignedJetRead432 target t d F out [] s=
      actualRecordPathRead a c target h out t d:=by
  unfold actualSelectedWickAssignedJetRead432
  rw [actualOrderedSlotProductJetEmpty432,actualSelectedWickAssignmentScalarFactor432]
  simp [hF]

theorem actualSelectedWickAssignedJetStep432
    (F:Fin n→List Mark→ℝ→ℂ)(a:Mark)(s:ℝ)(out:Finset Out)(l:List Mark)
    (hF:∀i p,HasDerivAt (F i p) (F i (a::p) s) s):
    HasDerivAt (actualSelectedWickAssignedJetRead432 target t d F out l)
      (actualSelectedWickAssignedJetRead432 target t d F out (a::l) s) s:=by
  unfold actualSelectedWickAssignedJetRead432
  exact (actualOrderedSlotProductJetStep432 F a s l hF).const_mul
    (actualSelectedWickConstant432 target t d out)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSelectedWickAssignedJetStep432
