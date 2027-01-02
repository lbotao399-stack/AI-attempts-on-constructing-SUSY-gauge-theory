import OriginalMarkedComplexGaussian944
/-! Exact original complex partition itself (including principal
complex Gaussian phase), not merely its magnitude. Same true Q
whitening and determinant, no independently chosen analytic branch.
-/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeComplexGaussianPartitionExact432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(b:ℂ)(hb:0<b.re):
    originalComplexPartition944 Q b=(( (Real.pi:ℂ)/(b/2))^(1/2:ℂ))^(Fintype.card I)/(Real.sqrt Q.det:ℂ):=by
  obtain ⟨M,u,hM,hq,ht⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  let f:=fun z:I→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)
  have hf:StronglyMeasurable f:=by
    dsimp [f]
    have h:=originalRealQuadraticMeas944 Q
    exact (by fun_prop:Measurable (fun z=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2))).stronglyMeasurable
  have qform:∀ z, originalRealQuadratic944 Q (M.toLin' z)=∑ i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  have eq:∀z,f (M.toLin' z)=Complex.exp (∑i,-(b/2)*(z i:ℂ)^2):=by
    intro z
    change Complex.exp (-b*(originalRealQuadratic944 Q (M.toLin' z):ℂ)/2)=_
    rw [qform]
    push_cast
    congr 1
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have h:=originalCommonComplexChange944 M hM f hf
  simp_rw [eq] at h
  rw [originalComplexDiagonal944 b hb,Finset.prod_const,Finset.card_univ] at h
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
  have hz:(Real.sqrt Q.det:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
  apply (eq_div_iff hz).2
  change (∫z,f z)*(Real.sqrt Q.det:ℂ)=_
  simpa [Complex.real_smul,mul_comm] using h.symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexGaussianPartitionExact432
