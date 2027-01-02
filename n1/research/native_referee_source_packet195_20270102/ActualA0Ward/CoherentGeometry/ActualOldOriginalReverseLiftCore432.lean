import OriginalActualPhysicalFlatSymbolEntry851
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
theorem actualOldOrdinaryOriginalReverseLift432(p:List Step)(i:Fin 4):
    signedNet (reverseGaugeRoute p) i= -signedNet p i:=by
  induction p with
  | nil=>simp [reverseGaugeRoute,signedNet]
  | cons s p ih=>
    rw [reverseGaugeRoute,signedNet_append,ih]
    rw [show signedNet (s::p) i=signedNet ([s]++p) i from rfl,signedNet_append]
    cases s with
    | inl j=>by_cases h:i=j <;> simp_all [signedNet,reverseStep,List.count_cons,eq_comm] <;> omega
    | inr j=>by_cases h:i=j <;> simp_all [signedNet,reverseStep,List.count_cons,eq_comm] <;> omega

theorem actualOldOrdinaryOriginalReverseLength432(p:List Step):(reverseGaugeRoute p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [reverseGaugeRoute,ih]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReverseLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReverseLength432
