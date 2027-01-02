import Step05ActualNativeLocalOccurrencePullback432
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology
open Filter
variable {X Y:Type}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
def rawTopNativeNumberedParameterCLM432{k:ℕ}(v:Fin k→X):(Fin k→ℝ)→L[ℝ]X:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun t=>∑i:Fin k,t i•v i
    map_add':=by intro t u;simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul':=by intro r t;simp [Pi.smul_apply,mul_smul,Finset.smul_sum] }
theorem rawTopNativeNumberedParameterUnit432{k:ℕ}(v:Fin k→X)(i:Fin k):
    rawTopNativeNumberedParameterCLM432 v (Pi.single i 1)=v i:=by
  classical
  change (∑j:Fin k,(Pi.single i (1:ℝ):Fin k→ℝ) j•v j)=v i
  simp [Pi.single_apply,Finset.sum_ite_eq']
theorem rawTopNativeCrossPeriodNumberedDerivative432(k:ℕ)
    (F:X→ℝ)(H:Y→ℝ)(hF:ContDiffAt ℝ k F 0)(hH:ContDiffAt ℝ k H 0)
    (v:Fin k→X)(w:Fin k→Y)
    (hGerm:F∘rawTopNativeNumberedParameterCLM432 v=ᶠ[𝓝 (0:Fin k→ℝ)] H∘rawTopNativeNumberedParameterCLM432 w):
    iteratedFDeriv ℝ k F 0 v/(k.factorial:ℝ)=iteratedFDeriv ℝ k H 0 w/(k.factorial:ℝ):=by
  have he:=((hGerm.iteratedFDeriv ℝ k).eq_of_nhds)
  rw [rawTopNativeLocalLinearJetPullback432 (rawTopNativeNumberedParameterCLM432 v) F k hF,
    rawTopNativeLocalLinearJetPullback432 (rawTopNativeNumberedParameterCLM432 w) H k hH] at he
  have hEq:=congrArg (fun T:ContinuousMultilinearMap ℝ (fun _:Fin k=>(Fin k→ℝ)) ℝ=>T (fun i=>Pi.single i 1)) he
  change iteratedFDeriv ℝ k F 0 (fun i=>rawTopNativeNumberedParameterCLM432 v (Pi.single i 1))=
    iteratedFDeriv ℝ k H 0 (fun i=>rawTopNativeNumberedParameterCLM432 w (Pi.single i 1)) at hEq
  simp only [rawTopNativeNumberedParameterUnit432] at hEq
  exact congrArg (fun z:ℝ=>z/(k.factorial:ℝ)) hEq
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeNumberedParameterUnit432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodNumberedDerivative432
