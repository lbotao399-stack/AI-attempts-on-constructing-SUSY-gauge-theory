import ActualPortTargetHeatPhysicalCutGeometry432
import ActualPortNativePfCutUnitNorm432
/-! Same literal physical spinJ cut reference, using the generic native
pf_unit proof and pointwise exact unitary identity rebind. No alternate phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1400000
theorem actualPortTargetPhysicalCutRef432(N:Side)[LinearOrder (Tx N (Fin 3))]:
    ‖pf (spin N (Fin 3) spinJ) (actualPortTargetLowerCut432 N)ᶜ‖=1:=by
  apply actualPortNativePfCutUnitNorm432
  · obtain ⟨hu,hv⟩:=actualPortTargetPhysicalSpinJUnit432 N
    constructor
    · ext i j
      have h:=congrFun (congrFun hv i) j
      by_cases hij:i=j
      · simpa only [Matrix.one_apply,if_pos hij] using h
      · simpa only [Matrix.one_apply,if_neg hij] using h
    · ext i j
      have h:=congrFun (congrFun hu i) j
      by_cases hij:i=j
      · simpa only [Matrix.one_apply,if_pos hij] using h
      · simpa only [Matrix.one_apply,if_neg hij] using h
  · exact (actualPortTargetSpinJRealityOnly432 N).2.1
  · have hde : (fun a b : Tx N (Fin 3) => LinearOrder.toDecidableEq a b) =
        (fun a b : Tx N (Fin 3) => instDecidableEqProd a b) := by
      funext a b
      exact Subsingleton.elim _ _
    rw [hde]
    exact actualPortTargetPhysicalCutCommute432 N
end
end Paper
#print axioms Paper.actualPortTargetPhysicalCutRef432
