import XuGap.OriginalMarkedGaussianProbability944
/-! Exact partition of the SAME original finite real comparison
Gaussian. Existing true whitening/Jacobian and separated Gaussian
integral now give determinant normalization, not just positivity or a
ratio estimate. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianPartitionDet432(Q:Matrix I I ℝ)(hQ:Q.PosDef):
    originalGaussianPartition944 Q=(Real.sqrt (2*Real.pi))^(Fintype.card I)/Real.sqrt Q.det:=by
  obtain ⟨M,u,hM,hq,ht⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  let f:=fun z:I→ℝ=>Real.exp (-originalRealQuadratic944 Q z/2)
  have hf:StronglyMeasurable f:=by
    dsimp [f]
    have h:=originalRealQuadraticMeas944 Q
    exact (by fun_prop : Measurable (fun z=>Real.exp (-originalRealQuadratic944 Q z/2))).stronglyMeasurable
  have eq:∀ z, f (M.toLin' z)=Real.exp (∑ i,-(1/2:ℝ)*(z i)^2):=by
    intro z
    change Real.exp (-originalRealQuadratic944 Q (M.toLin' z)/2)=_
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    congr 1
    simp only [one_mul]
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have h:=originalCommonGaussianChange944 M hM f hf
  simp_rw [eq] at h
  rw [originalGaussianSeparated944 (fun _=>(1/2:ℝ))] at h
  have hd:=congrArg Matrix.det hq
  rw [Matrix.det_mul,Matrix.det_mul,show star M=Mᴴ from rfl,Matrix.det_conjTranspose,star_trivial,Matrix.det_one] at hd
  have hd2:Q.det*M.det^2=1:=by rw [←hd];ring
  have habs:|M.det⁻¹| =Real.sqrt Q.det:=by
    apply (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,inv_pow,Real.sq_sqrt hQ.det_pos.le]
    calc
      _=(Q.det*M.det^2)*(M.det^2)⁻¹:=by rw [hd2,one_mul]
      _=Q.det:=by rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hM),mul_one]
  rw [habs] at h
  have hz:Real.sqrt Q.det≠0:=(Real.sqrt_pos.2 hQ.det_pos).ne'
  apply (eq_div_iff hz).2
  change (∫ z,f z)*Real.sqrt Q.det=_
  rw [mul_comm,←h]
  rw [show Real.pi/(1/2:ℝ)=2*Real.pi by ring]
  simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianPartitionDet432
