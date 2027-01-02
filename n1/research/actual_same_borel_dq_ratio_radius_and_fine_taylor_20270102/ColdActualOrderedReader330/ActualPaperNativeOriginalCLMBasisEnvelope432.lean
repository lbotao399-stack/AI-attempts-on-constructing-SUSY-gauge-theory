import YM.CF.Fock.Ket
import YM.RG.Bounded
import Mathlib.Analysis.Normed.Operator.Bilinear
/-! Finite genuine Fock basis envelope for the entire continuous
linear operator. If every fixed coarse basis-ket evaluation has an
envelope under the same raw arguments, the operator itself has one.
No before-volume estimate inferred from finite cardinality. -/
namespace Paper
open YM YM.CF MeasureTheory Matrix Finset
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {ι n:Type*}[Fintype n][DecidableEq n][MeasurableSpace ι]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E][SecondCountableTopology (Ket n→L[ℂ]E)]
local instance : MeasurableSpace (Ket n→L[ℂ]E):=borel _
local instance : BorelSpace (Ket n→L[ℂ]E):=⟨rfl⟩

def actualPaperNativeOriginalBasisColumnCLM432(i:n):E→L[ℂ](Ket n→L[ℂ]E):=
  ContinuousLinearMap.smulRightL ℂ (Ket n) E (innerSL ℂ (basisKet i))

theorem actualPaperNativeOriginalCLMBasisExpand432(L:Ket n→L[ℂ]E):
    L=∑i:n,actualPaperNativeOriginalBasisColumnCLM432 i (L (basisKet i)):=by
  ext v
  rw [ContinuousLinearMap.sum_apply]
  simp only [actualPaperNativeOriginalBasisColumnCLM432,ContinuousLinearMap.smulRightL_apply_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,basis_inner]
  simp_rw [←map_smul]
  rw [←map_sum]
  congr 1
  symm
  exact basis_expand v

theorem actualPaperNativeOriginalCLMBasisEnvelope432(L:ι→Ket n→L[ℂ]E)
    (h:∀i:n,RG.Envelope (fun x=>L x (basisKet i))):
    RG.Envelope L:=by
  classical
  choose C hC using fun i=>(h i).cost
  have he:Measurable L:=by
    have hL: L=fun x=>∑i:n,actualPaperNativeOriginalBasisColumnCLM432 i (L x (basisKet i)):=by
      funext x
      exact actualPaperNativeOriginalCLMBasisExpand432 (L x)
    rw [hL]
    exact Finset.measurable_sum _ fun i hi=>
      (actualPaperNativeOriginalBasisColumnCLM432 (E:=E) i).continuous.measurable.comp (h i).meas
  refine ⟨he,∑i:n,‖actualPaperNativeOriginalBasisColumnCLM432 (E:=E) i‖*C i,?_⟩
  intro x
  rw [actualPaperNativeOriginalCLMBasisExpand432 (L x)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  exact ((actualPaperNativeOriginalBasisColumnCLM432 (E:=E) i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg _))
end
end Paper
#print axioms Paper.actualPaperNativeOriginalCLMBasisExpand432
#print axioms Paper.actualPaperNativeOriginalCLMBasisEnvelope432
