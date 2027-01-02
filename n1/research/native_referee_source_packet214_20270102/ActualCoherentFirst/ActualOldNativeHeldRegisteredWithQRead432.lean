import ActualOldNativeHeldRegisteredInputWithQCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{C K:Type}
 [Fintype C][Fintype K][DecidableEq C]
variable (X : @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace n) (Link m) C K n m)
variable (Fell:FlatSymbol HistTwo HistTwo) (R:ℕ)
variable (U V:Config n) (Q Q':Config m)
local notation "D" => (actualOldNativeHeldRegisteredInputWithQ432 X Fell R U Q).eval
local notation "E" => (actualOldNativeHeldRegisteredInputWithQ432 X Fell R V Q').eval
def actualOldNativeRegisteredFineInputRead432(p:FC (RegisteredFace n)):Finset (Link n):=
  if p.2.1=0 then actualOldRegisteredFaceReads432 p.1
  else actualOldNativeRegisteredFineSecondaryReads432 R p.1

theorem actualOldNativeRegisteredFineInputWithQReadEq432(p:FC (RegisteredFace n))
    (h:∀e∈actualOldNativeRegisteredFineInputRead432 R p,U e=V e):
    (D).fine p=(E).fine p:=by
  rcases p with ⟨p,i,c⟩
  simp only [actualOldNativeRegisteredInputWithQFine432]
  by_cases hi:i=0
  · simp only [if_pos hi]
    have hF:∀e∈actualOldRegisteredFaceReads432 p,U e=V e:=by
      intro e he;exact h e (by simpa [actualOldNativeRegisteredFineInputRead432,hi] using he)
    unfold faceK
    exact congrArg (fun g=>Real.sqrt X.cd*curvature g c) (actualOldRegisteredFaceReadEq432 U V p hF)
  · rw [if_neg hi,if_neg hi,actualOldNativeRegisteredFineSecondaryInputEq432,
      actualOldNativeRegisteredFineSecondaryInputEq432]
    apply actualOldNativeRegisteredFineSecondaryReadEq432
    intro e he
    exact h e (by simpa [actualOldNativeRegisteredFineInputRead432,hi] using he)

theorem actualOldNativeRegisteredNoiseInputWithQReadEq432(b:BC (Link m)) (h:Q b.1=Q' b.1):
    (D).noise b=(E).noise b:=by
  simp only [actualOldNativeRegisteredInputWithQNoise432,h]


theorem actualOldNativeRegisteredNoiseEnergyWithQReadEq432(e:(Link m)) (h:Q e=Q' e):
    noiseEnergy D e=noiseEnergy E e:=by
  apply actualOldNativeHeldNoiseEnergyReadEq432 D E
    (actualOldNativeRegisteredFixedRowsWithQ432 X Fell R U V Q Q')
  · simp only [actualOldNativeRegisteredInputWithQNoiseChord432,h]
  · intro c
    exact actualOldNativeRegisteredNoiseInputWithQReadEq432 X Fell R U V Q Q' (e,c) h

def actualOldNativeRegisteredFineEnergyRead432(p:(RegisteredFace n)):Finset (Link n):=
  actualOldRegisteredFaceReads432 p∪actualOldSelectorTestReads432 X.t X.rsel p∪
    actualOldNativeRegisteredFineSecondaryReads432 R p
theorem actualOldNativeRegisteredFineEnergyWithQReadEq432(p:(RegisteredFace n))
    (h:∀e∈actualOldNativeRegisteredFineEnergyRead432 X R p,U e=V e):
    fineEnergy D p=fineEnergy E p:=by
  apply actualOldNativeHeldFineEnergyReadEq432 D E
    (actualOldNativeRegisteredFixedRowsWithQ432 X Fell R U V Q Q') p
  · simp only [actualOldNativeRegisteredInputWithQChord432]
    exact congrArg chord (actualOldRegisteredFaceReadEq432 U V p (fun e he=>h e
      (Finset.mem_union_left _ (Finset.mem_union_left _ he))))
  · simp only [actualOldNativeRegisteredInputWithQMask432]
    exact actualOldSelectorStructuralReadEq432 U V X.t X.rsel p (fun e he=>h e
      (Finset.mem_union_left _ (Finset.mem_union_right _ he)))
  · intro i c
    apply actualOldNativeRegisteredFineInputWithQReadEq432
    intro e he
    by_cases hi:i=0
    · exact h e (Finset.mem_union_left _ (Finset.mem_union_left _
        (by simpa [actualOldNativeRegisteredFineInputRead432,hi] using he)))
    · exact h e (Finset.mem_union_right _
        (by simpa [actualOldNativeRegisteredFineInputRead432,hi] using he))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineInputWithQReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredNoiseInputWithQReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredNoiseEnergyWithQReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineEnergyWithQReadEq432
