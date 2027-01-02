import ActualOldNativeFixedPathObservable432
import ActualOldNativeClippedWickValueMeasurable432
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948 MeasureTheory
noncomputable section
variable {Z SK Out:Type}[MeasurableSpace Z][Fintype SK][Fintype Out][LinearOrder Out]
variable {n:ℕ}
theorem actualOldNativeFixedPathObservableMeasurable432(key:Fin n↪SK)
    (O:ActualOldNativeHeldPathFamily432 Z SK Out)(C:ActualOldNativeHeldPathFamily432 Z SK SK)
    (out:Finset Out)(h:ℝ)(scalar:Z→ℂ)(rare:Z→Prop)
    (hO:∀i o p,Measurable (fun z=>O.coeff z i o p))
    (hC:∀i j p,Measurable (fun z=>C.coeff z i j p))
    (hS:Measurable scalar)(hR:MeasurableSet {z:Z|rare z}):
    Measurable (actualOldNativeFixedPathObservable432 key O C out h scalar rare):=by
  classical
  letI : ∀i:Fin n,Fintype (ActualOldNativeOpenOccurrence432 key O i):=fun i=>by
    letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
    infer_instance
  letI : ∀i:Fin n,∀j:SK,Fintype (ActualOldNativePairOccurrence432 key C i j):=
    fun i j=>C.shape.finite (key i) j
  unfold actualOldNativeFixedPathObservable432
  apply actualOldNativeClippedWickValueMeasurable432
  · intro i p
    exact hO (key i) p.1 p.2
  · intro i j p
    exact hC (key i) j p
  · exact hS
  · exact hR
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPathObservableMeasurable432
