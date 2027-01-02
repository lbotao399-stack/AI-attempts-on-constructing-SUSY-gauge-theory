import ActualOldNativeFixedPathWick432
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {Z SK Out:Type}[Fintype SK][Fintype Out][LinearOrder Out]
variable {n:ℕ}
def actualOldNativeFixedPathObservable432(key:Fin n↪SK)
    (O:ActualOldNativeHeldPathFamily432 Z SK Out)(C:ActualOldNativeHeldPathFamily432 Z SK SK)
    (out:Finset Out)(h:ℝ)(scalar:Z→ℂ)(rare:Z→Prop)(z:Z):ℂ:=by
  letI : ∀i:Fin n,Fintype (ActualOldNativeOpenOccurrence432 key O i):=fun i=>by
    letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
    infer_instance
  letI : ∀i:Fin n,∀j:SK,Fintype (ActualOldNativePairOccurrence432 key C i j):=
    fun i j=>C.shape.finite (key i) j
  exact actualClippedWickValue (actualOldNativeFixedPathWick432 key O C out h scalar) rare z
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPathObservable432
