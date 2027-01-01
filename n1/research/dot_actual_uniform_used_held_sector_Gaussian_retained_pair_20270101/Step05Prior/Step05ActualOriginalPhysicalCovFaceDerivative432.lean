import Step05ActualOriginalPhysicalFineAnalytic432

/-! Actual complete transported curvature leaf semantic Taylor
series for every real physical lifted route, not an arbitrary jet.
This provides individual inherited C3/C4 physical terms; no
full inherited weighted bank convergence claimed here. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable {n:ℕ}[NeZero n]

theorem rawTopActualCovFaceCoefficientMass432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3)(B r:ℝ)(hB:0≤B)(hr:0≤r)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B):
    Summable (fun k=>‖rawTopPhysicalCovFaceCoeff432 A x p i j k a‖*r^k):=by
  let C:=‖rawTopColorCoeffCLM432 a‖*‖rawTopLieProjectionCLM432‖
  let b:=((2*(p.length:ℝ)+4)*B)*r
  have hS:= (Real.summable_pow_div_factorial b).mul_left C
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) _ hS
  intro k
  rw [Real.norm_eq_abs]
  calc
    _≤(C*(((2*(p.length:ℝ)+4)*B)^k/(k.factorial:ℝ)))*r^k:=
      mul_le_mul_of_nonneg_right (rawTopPhysicalCovariantLeafPrice432 A x p i j k a B hB hA) (pow_nonneg hr _)
    _=_:=by dsimp [b,C];rw [mul_pow ((2*(p.length:ℝ)+4)*B) r];ring

theorem rawTopActualCovFaceAnalytic432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3)(B:ℝ)(hB:0≤B)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B):
    AnalyticAt ℝ (fun w=>rawTopRealCovFaceValue432 A w x p i j a) 0:=by
  apply rawTopOriginalPhysicalScalarAnalytic432 _ (fun k=>rawTopPhysicalCovFaceCoeff432 A x p i j k a) 1 (by norm_num)
  · simpa using rawTopActualCovFaceCoefficientMass432 A x p i j a B 1 hB (by norm_num) hA
  · intro w _
    exact (rawTopRealCovFaceHasSum432 A w x p i j a).tsum_eq.symm

theorem rawTopActualCovFaceDerivative432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3)(B:ℝ)(hB:0≤B)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(k:ℕ):
    rawTopNormalizedTaylor432 (fun w=>rawTopRealCovFaceValue432 A w x p i j a) k=
      rawTopPhysicalCovFaceCoeff432 A x p i j k a:=by
  rw [rawTopNormalizedTaylorEq432]
  apply rawTopOriginalPhysicalScalarDerivative432 _ _ 1 (by norm_num)
  · simpa using rawTopActualCovFaceCoefficientMass432 A x p i j a B 1 hB (by norm_num) hA
  · intro w _
    exact (rawTopRealCovFaceHasSum432 A w x p i j a).tsum_eq.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualCovFaceCoefficientMass432
#print axioms Step17Source.Occupied.Marked.rawTopActualCovFaceAnalytic432
#print axioms Step17Source.Occupied.Marked.rawTopActualCovFaceDerivative432
