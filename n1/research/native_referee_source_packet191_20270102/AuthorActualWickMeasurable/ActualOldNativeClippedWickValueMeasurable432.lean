import OriginalActualGeneratedComponentWickCore851
import ActualOldNativeOriginalWickClippedMeasurable432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualWickGeneratedBase851 ActualWickPhysicalKey851
open MeasureTheory
noncomputable section
variable {Z Out SK:Type}[MeasurableSpace Z][LinearOrder Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
theorem actualOldNativeClippedWickValueMeasurable432
    (W:ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT))
    (hO:∀i p,Measurable (fun z=>W.openCoeff z i p))
    (hC:∀i j p,Measurable (fun z=>W.pairCoeff z i j p))
    (hS:Measurable W.scalar)(rare:Z→Prop)(hr:MeasurableSet {z:Z|rare z}):
    Measurable (actualClippedWickValue W rare):=by
  classical
  unfold actualClippedWickValue
  exact actualOldNativeOriginalWickClippedMeasurable432 W.openCoeff
    (fun z i j=>W.pairCoeff z i (W.key j)) W.target W.h hO
    (fun i j p=>hC i (W.key j) p) W.out W.scalar hS rare hr
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeClippedWickValueMeasurable432
