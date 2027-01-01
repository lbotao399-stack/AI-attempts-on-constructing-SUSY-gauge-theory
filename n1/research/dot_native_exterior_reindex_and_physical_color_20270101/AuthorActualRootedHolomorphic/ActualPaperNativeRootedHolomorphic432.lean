import ActualPaperNativeRootedScalar432
import ActualPaperNativeRootedForceProperties432
import ActualOldComplexScalarStartupHolomorphy432
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000
variable {n:Side}{E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
theorem actualPaperNativeRootedScalarLinear432(c:Clip)(β:ℝ)(X:ActualNativeStartupHub432 n)(U:Config SU.group n):
    actualPaperNativeRootedScalar432 c β X U=β*actualPaperNativeRootedScalar432 c 1 X U:=by
  unfold actualPaperNativeRootedScalar432
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  by_cases h:touched p=X.val.2 <;> simp [h,actualPaperNativeResidualCoeff432] <;> ring
/-- Actual rooted regular scalar arrays satisfy the same upper/lower
complex continuation as original HoloCorr on every fixed physical field. -/
theorem actualPaperNativeRootedRegularHolo432(c:Clip)(X:ActualNativeStartupHub432 n)(U:Config SU.group n)
    (v:E)(S:Set ℂ)(f:ℂ→ℂ)(hS:IsOpen S)(hf:DifferentiableOn ℂ f S):
    DifferentiableOn ℂ (fun z=>
      actualPaperNativeRootedScalar432 c (f z).re X U • v+
      Complex.I • (actualPaperNativeRootedScalar432 c (f z).im X U • v)) S ∧
    DifferentiableOn ℂ (fun z=>
      actualPaperNativeRootedScalar432 c (f (starRingEnd ℂ z)).re X U • v-
      Complex.I • (actualPaperNativeRootedScalar432 c (f (starRingEnd ℂ z)).im X U • v))
      ((starRingEnd ℂ) ⁻¹' S):=by
  obtain ⟨hPlus,hMinus⟩:=ActualOldComplexScalarStartupHolomorphy.holo
    (actualPaperNativeRootedScalar432 c 1 X U • v) S f hS hf
  constructor
  · apply hPlus.congr
    intro z _
    rw [actualPaperNativeRootedScalarLinear432 c (f z).re X U,
      actualPaperNativeRootedScalarLinear432 c (f z).im X U,mul_smul,mul_smul]
  · apply hMinus.congr
    intro z _
    rw [actualPaperNativeRootedScalarLinear432 c (f (starRingEnd ℂ z)).re X U,
      actualPaperNativeRootedScalarLinear432 c (f (starRingEnd ℂ z)).im X U,mul_smul,mul_smul]
/-- Actual complete complex rooted force payload, holomorphic in scalar
coupling, no complexification of the underlying compact gauge fields. -/
theorem actualPaperNativeRootedForcePairHolo432(c:Clip)(b:BudgetPoint)(r:ℝ)(X:ActualNativeStartupForce432 n)(U:Config SU.group n)
    (v:E)(S:Set ℂ)(f:ℂ→ℂ)(hS:IsOpen S)(hf:DifferentiableOn ℂ f S):
    let g:=fun z=>actualPaperNativeRootedForceComplex432 c b (f z) r X U
    DifferentiableOn ℂ (fun z=>(g z).re • v+Complex.I • ((g z).im • v)) S ∧
    DifferentiableOn ℂ (fun z=>(g (starRingEnd ℂ z)).re • v-Complex.I • ((g (starRingEnd ℂ z)).im • v))
      ((starRingEnd ℂ) ⁻¹' S):=by
  intro g
  have hg:DifferentiableOn ℂ g S:=fun z hz=>(actualPaperNativeRootedForceHolo432 c b r X U (f z)).comp_differentiableWithinAt z (hf z hz)
  exact ActualOldComplexScalarStartupHolomorphy.holo v S g hS hg
theorem actualPaperNativeRootedRegularImagZero432(c:Clip)(X:ActualNativeStartupHub432 n)(U:Config SU.group n):
    actualPaperNativeRootedScalar432 c 0 X U=0:=by rw [actualPaperNativeRootedScalarLinear432,zero_mul]
theorem actualPaperNativeRootedForceImagZero432(c:Clip)(b:BudgetPoint)(β r:ℝ)(X:ActualNativeStartupForce432 n)(U:Config SU.group n):
    (actualPaperNativeRootedForceComplex432 c b (β:ℂ) r X U).im=0:=by
  rw [actualPaperNativeRootedForceReal432,Complex.ofReal_im]
end
end Paper
#print axioms Paper.actualPaperNativeRootedScalarLinear432
#print axioms Paper.actualPaperNativeRootedRegularHolo432
#print axioms Paper.actualPaperNativeRootedForcePairHolo432
#print axioms Paper.actualPaperNativeRootedRegularImagZero432
#print axioms Paper.actualPaperNativeRootedForceImagZero432
