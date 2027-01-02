import ActualOldNativeFixedPathObservable432
import OriginalActualWickGeneratedBase851
namespace XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualWickOrderedRecords851 XuGap.ActualRecordPathAssignments851 XuGap.ActualExteriorCoefficientRead851
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {Out:Type}[LinearOrder Out]

theorem rawP3TwoOpenBaseRead432 {O:Fin 2→Type}[∀i,Fintype (O i)]{P:(i:Fin 2)→Fin 2→Type}[∀i j,Fintype (P i j)]
 (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(out:Finset Out)(hc:∀p:P 0 1,c 0 1 p=0):
 originalActualBaseRead a c target h out=actualOutputCoefficient out (openProduct (trueOpenKernel a target) ([0,1]:List (Fin 2))):=by
 unfold originalActualBaseRead
 rw [actualOccupiedOrderedWickOpen]
 rw [show List.finRange 2=([0,1]:List (Fin 2)) by decide]
 simp [actualWickRecords,extendFirstRecord,firstContractRecords,recordsValue,evaluateRecord,pairProduct,openProduct,truePairKernel,hc]

variable {Z SK:Type}[Fintype SK][Fintype Out]
def actualOldNativeRawP3OpenOutput432(key:Fin 2↪SK)(O:ActualOldNativeHeldPathFamily432 Z SK Out)(out:Finset Out)(z:Z):ℂ:=by
 letI:∀i:Fin 2,Fintype (ActualOldNativeOpenOccurrence432 key O i):=fun i=>by
   letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
   infer_instance
 exact actualOutputCoefficient out (openProduct (trueOpenKernel (fun i (p:ActualOldNativeOpenOccurrence432 key O i)=>O.coeff z (key i) p.1 p.2) (fun _ p=>p.1)) ([0,1]:List (Fin 2)))

theorem actualOldNativeFixedPathP3TwoOpenRead432(key:Fin 2↪SK)(O:ActualOldNativeHeldPathFamily432 Z SK Out)(C:ActualOldNativeHeldPathFamily432 Z SK SK)
 (out:Finset Out)(h:ℝ)(rare:Z→Prop)(z:Z)(hc:∀p:C.shape.Path (key 0) (key 1),C.coeff z (key 0) (key 1) p=0):
 actualOldNativeFixedPathObservable432 key O C out h (fun _=>1) rare z =
    if rare z then actualOldNativeRawP3OpenOutput432 key O out z else 0:=by
 classical
 unfold actualOldNativeFixedPathObservable432
 rw [actualOldNativeFixedPathWickRead432]
 by_cases hr:rare z
 · rw [if_pos hr,if_pos hr,one_mul]
   unfold actualOldNativeRawP3OpenOutput432
   letI (i:Fin 2):Fintype (ActualOldNativeOpenOccurrence432 key O i):=by
     letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
     infer_instance
   letI (i j:Fin 2):Fintype (ActualOldNativePairOccurrence432 key C i (key j)):=C.shape.finite (key i) (key j)
   exact rawP3TwoOpenBaseRead432 _ _ _ _ _ hc
 · rw [if_neg hr,if_neg hr]
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.rawP3TwoOpenBaseRead432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPathP3TwoOpenRead432
