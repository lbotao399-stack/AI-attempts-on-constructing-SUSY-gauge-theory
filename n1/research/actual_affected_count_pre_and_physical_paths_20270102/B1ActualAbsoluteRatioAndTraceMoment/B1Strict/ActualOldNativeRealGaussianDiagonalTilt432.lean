import ActualOldNativeGaussianIntegralNormalize432
/-! Exact positive diagonal marked moment on SAME original real
Gaussian, with true trace bound, no ambient dimension factor. The
positive half-precision budget is explicit; no new physical fit. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianDiagonalTiltQuadratic432(Q:Matrix I I ℝ)(d:I→ℝ)(p:ℝ)(z:I→ℝ):
    originalRealQuadratic944 (Q-(2*p)•Matrix.diagonal d) z=
      originalRealQuadratic944 Q z-2*p*(∑i:I,d i*(z i)^2):=by
  unfold originalRealQuadratic944
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul]
  change _=_-2*p*_
  congr 1
  exact congrArg (fun x:ℝ=>(2*p)*x) (originalRealQuadraticDiagonal944 d z)

theorem actualOldNativeGaussianDiagonalTiltMoment432(C:Matrix I I ℝ)(hC:C.PosDef)(d:I→ℝ)(p:ℝ)
    (hT:((2*p)•Matrix.diagonal d).PosSemidef)
    (hHalf:((1/2:ℝ)•C⁻¹-(2*p)•Matrix.diagonal d).PosSemidef):
    (∫z,Real.exp (p*(∑i:I,d i*(z i)^2)) ∂originalGaussianMeasure944 C⁻¹)≤
      Real.exp (2*p*(∑i:I,d i*C i i)):=by
  let Q:=C⁻¹
  let T:Matrix I I ℝ:=(2*p)•Matrix.diagonal d
  let f:=fun z:I→ℝ=>Real.exp (p*(∑i:I,d i*(z i)^2))
  have hQ:Q.PosDef:=hC.inv
  have hQC:Q*C=1:=Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit
  have hN:=actualOldNativeGaussianIntegralNormalize432 Q hQ f
  have he(z:I→ℝ):Real.exp (-originalRealQuadratic944 Q z/2) • f z=
      Real.exp (-originalRealQuadratic944 (Q-T) z/2):=by
    change Real.exp (-originalRealQuadratic944 Q z/2)*Real.exp (p*(∑i:I,d i*(z i)^2))=_
    rw [←Real.exp_add,actualOldNativeGaussianDiagonalTiltQuadratic432]
    congr 1
    ring
  simp_rw [he] at hN
  have hZ:=originalGaussianPartitionPositive944 Q hQ
  have hM:(∫z,f z ∂originalGaussianMeasure944 Q)=
      (∫z,Real.exp (-originalRealQuadratic944 (Q-T) z/2))/originalGaussianPartition944 Q:=by
    apply (eq_div_iff hZ.ne').2
    simpa [smul_eq_mul,mul_comm] using hN.symm
  change (∫z,f z ∂originalGaussianMeasure944 Q)≤_
  rw [hM]
  have h:=originalPhysicalMarkedGaussianBound944 C Q T hQ hQC hT hHalf
  have ht:Matrix.trace (C*T)=2*p*(∑i:I,d i*C i i):=by
    unfold T
    rw [Matrix.mul_smul,Matrix.trace_smul]
    simp only [smul_eq_mul,Matrix.trace,Matrix.mul_diagonal]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (C*Matrix.diagonal d) i i=d i*C i i
    rw [Matrix.mul_diagonal]
    ring
  rw [←ht]
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianDiagonalTiltQuadratic432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianDiagonalTiltMoment432
