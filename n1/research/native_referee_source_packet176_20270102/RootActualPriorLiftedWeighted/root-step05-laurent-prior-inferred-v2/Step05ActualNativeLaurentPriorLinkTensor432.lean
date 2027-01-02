import Step05ActualNativeLaurentPriorRouteLength432
import Step05ActualNativeGenericWeightedFiniteTensor432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
/-- Inferred literal original C3 and C4 link tensor weighted summability
from the exact numbered physical link cover and coordinate equivalence. -/
noncomputable abbrev rawTopNativeActualC3LinkTensorWeighted432 :=
  fun (K:RawTopOriginalC3LinkCover432) (η:ℝ) (hK:∀a:Fin 3→Fin 4,∀c:Fin 3→Fin 3,Summable (fun z=>rawTopNativeLaurentWeight432 η (rawTopNativeLaurentCoordEquiv432 2 z)*|K z a c|)) (c:Fin 3→Fin 3) (S:Fin 3→Finset (Fin 4)) =>
    rawTopNativeGenericWeightedFiniteTensor432 (rawTopNativeLaurentCoordEquiv432 2)
      (rawTopNativeLaurentWeight432 η) (fun _=>(Real.exp_pos _).le)
      (fun z a=>K z a c) (fun a=>∀j,S j={a j}) (fun a=>hK a c)
noncomputable abbrev rawTopNativeActualC4LinkTensorWeighted432 :=
  fun (K:RawTopOriginalC4LinkCover432) (η:ℝ) (hK:∀a:Fin 4→Fin 4,∀c:Fin 4→Fin 3,Summable (fun z=>rawTopNativeLaurentWeight432 η (rawTopNativeLaurentCoordEquiv432 3 z)*|K z a c|)) (c:Fin 4→Fin 3) (S:Fin 4→Finset (Fin 4)) =>
    rawTopNativeGenericWeightedFiniteTensor432 (rawTopNativeLaurentCoordEquiv432 3)
      (rawTopNativeLaurentWeight432 η) (fun _=>(Real.exp_pos _).le)
      (fun z a=>K z a c) (fun a=>∀j,S j={a j}) (fun a=>hK a c)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3LinkTensorWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4LinkTensorWeighted432
