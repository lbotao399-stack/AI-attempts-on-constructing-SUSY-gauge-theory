import Step05ActualNativePolarTensorReconstruct432
import Step05ActualNativeFiniteOrderLineCoefficient432
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology
open Filter
variable {X Y:Type}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
theorem rawTopNativeCrossPeriodSymmetricDerivative432(k:ℕ)
    (F:X→ℝ)(H:Y→ℝ)(hF:ContDiffAt ℝ k F 0)(hH:ContDiffAt ℝ k H 0)
    (v:Fin k→X)(w:Fin k→Y)
    (hLine:∀S:Finset (Fin k),(fun s:ℝ=>F (s •∑j∈S,v j))=ᶠ[𝓝 (0:ℝ)](fun s:ℝ=>H (s •∑j∈S,w j))):
    rawTopNativeSymmetricPolarForm432 (iteratedFDeriv ℝ k F 0).toMultilinearMap v/(k.factorial:ℝ)=
      rawTopNativeSymmetricPolarForm432 (iteratedFDeriv ℝ k H 0).toMultilinearMap w/(k.factorial:ℝ):=by
  have he(S:Finset (Fin k)):iteratedFDeriv ℝ k F 0 (fun _=>∑j∈S,v j)=
      iteratedFDeriv ℝ k H 0 (fun _=>∑j∈S,w j):=by
    rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F _ k hF,
      ←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 H _ k hH]
    rw [((hLine S).iteratedFDeriv ℝ k).eq_of_nhds]
  rw [rawTopNativeSymmetricPolarFormExact432,rawTopNativeSymmetricPolarFormExact432]
  congr 2
  apply Finset.sum_congr rfl
  intro S _
  exact congrArg (fun t:ℝ=>(-1:ℝ)^(k-S.card)*t) (he S)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodSymmetricDerivative432
