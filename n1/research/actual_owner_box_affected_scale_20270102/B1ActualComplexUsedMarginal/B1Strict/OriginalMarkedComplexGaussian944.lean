import XuGap.OriginalMarkedGaussianProbability944

/-! Original Spin Gaussian §2 Eq(3): on the SAME selected real
coordinates and positive precision Q, the absolute normalized
complex Gaussian density differs from its real comparison only
by (norm β / Re β)^{d/2}. No per-bond artificial factor.
This is the finite complex Gaussian integral, not the original
physical covariance transport or marginal source theorem. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def originalComplexPartition944 (Q:Matrix ι ι ℝ) (b:ℂ) : ℂ :=
  ∫ z:ι→ℝ,Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)

theorem originalCommonComplexChange944 (M:Matrix ι ι ℝ) (hM:M.det≠0)
    (f:(ι→ℝ)→ℂ) (hf:StronglyMeasurable f) :
    (∫ z:ι→ℝ,f (M.toLin' z))=|M.det⁻¹| • (∫ z:ι→ℝ,f z) := by
  have hm:Measurable M.toLin':=M.toLin'.continuous_of_finiteDimensional.measurable
  rw [←integral_map_of_stronglyMeasurable hm hf,Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)]

omit [DecidableEq ι] in
theorem originalComplexDiagonal944 (b:ℂ) (hb:0<b.re) :
    (∫ z:ι→ℝ,Complex.exp (∑ i,-(b/2)*(z i:ℂ)^2)) =
      ∏ _i:ι,((Real.pi:ℂ)/(b/2))^(1/2:ℂ) := by
  simp_rw [Complex.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _=>ℝ) (fun _ z=>Complex.exp (-(b/2)*(z:ℂ)^2))]
  refine Finset.prod_congr rfl fun i _=>integral_gaussian_complex ?_
  simpa [Complex.div_ofNat_re] using (show 0<b.re/2 by positivity)

omit [DecidableEq ι] in
theorem originalComplexDiagonalNorm944 (b:ℂ) (hb:0<b.re) :
    ‖∫ z:ι→ℝ,Complex.exp (∑ i,-(b/2)*(z i:ℂ)^2)‖ =
      (Real.sqrt (Real.pi/(‖b‖/2)))^(Fintype.card ι) := by
  rw [originalComplexDiagonal944 b hb,norm_prod,Finset.prod_const,Finset.card_univ]
  congr 1
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,norm_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,show ‖(2:ℂ)‖=2 by norm_num,Real.sqrt_eq_rpow]

theorem originalComplexPartitionCompare944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) (b:ℂ) (hb:0<b.re) :
    0<‖originalComplexPartition944 Q b‖ ∧
    (originalGaussianPartition944 (b.re • Q))/‖originalComplexPartition944 Q b‖ =
      (‖b‖/b.re)^((Fintype.card ι:ℝ)/2) := by
  obtain ⟨M,u,hM,hq,_⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  have qform:∀ z, originalRealQuadratic944 Q (M.toLin' z)=∑ i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  let f:=fun z:ι→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)
  let g:=fun z:ι→ℝ=>Real.exp (-originalRealQuadratic944 (b.re • Q) z/2)
  have hqmeas:=originalRealQuadraticMeas944 Q
  have hgmeas:=originalRealQuadraticMeas944 (b.re • Q)
  have hf:StronglyMeasurable f:=by dsimp [f]; exact (by fun_prop:Measurable (fun z=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2))).stronglyMeasurable
  have hg:StronglyMeasurable g:=by dsimp [g]; exact (by fun_prop:Measurable (fun z=>Real.exp (-originalRealQuadratic944 (b.re • Q) z/2))).stronglyMeasurable
  have fform:∀ z,f (M.toLin' z)=Complex.exp (∑ i,-(b/2)*(z i:ℂ)^2):=by
    intro z
    change Complex.exp (-b*(originalRealQuadratic944 Q (M.toLin' z):ℂ)/2)=_
    rw [qform]
    push_cast
    congr 1
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have gform:∀ z,g (M.toLin' z)=Real.exp (∑ i,-(b.re/2)*(z i)^2):=by
    intro z
    change Real.exp (-originalRealQuadratic944 (b.re • Q) (M.toLin' z)/2)=_
    have e:originalRealQuadratic944 (b.re • Q) (M.toLin' z)=b.re*originalRealQuadratic944 Q (M.toLin' z):=by
      simp only [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    rw [e,qform]
    congr 1
    rw [←neg_mul,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hfint:=originalCommonComplexChange944 M hM f hf
  simp_rw [fform] at hfint
  have hfn:=congrArg norm hfint
  rw [originalComplexDiagonalNorm944 b hb,norm_smul,Real.norm_eq_abs,abs_abs] at hfn
  have hgint:=originalCommonGaussianChange944 M hM g hg
  simp_rw [gform] at hgint
  rw [originalGaussianSeparated944 (fun _=>b.re/2),Finset.prod_const,Finset.card_univ] at hgint
  have hn:0<‖b‖:=norm_pos_iff.mpr fun h=>by simp [h] at hb
  have hp:0<Real.sqrt (Real.pi/(‖b‖/2)):=Real.sqrt_pos.2 (by positivity)
  have hfnpos:0<‖∫ z,f z‖:=pos_of_mul_pos_right (hfn ▸ pow_pos hp _) (abs_nonneg _)
  refine ⟨hfnpos,?_⟩
  change (∫ z,g z)/‖∫ z,f z‖=_
  have hc:|M.det⁻¹|≠0:=abs_ne_zero.mpr (inv_ne_zero hM)
  rw [←mul_div_mul_left _ _ hc,←hgint,←hfn,←div_pow]
  have e:Real.pi/(b.re/2)/(Real.pi/(‖b‖/2))=‖b‖/b.re:=by
    field_simp [hb.ne',hn.ne',Real.pi_pos.ne'] <;> ring
  have es:Real.sqrt (Real.pi/(b.re/2))/Real.sqrt (Real.pi/(‖b‖/2))=Real.sqrt (‖b‖/b.re):=by
    rw [←Real.sqrt_div (by positivity : 0≤Real.pi/(b.re/2)),e]
  rw [es,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring


/-- Eq(3) pointwise absolute density on the same real coordinates. -/
theorem originalComplexDensityMagnitude944 (Q:Matrix ι ι ℝ) (hQ:Q.PosDef) (b:ℂ) (hb:0<b.re)
    (z:ι→ℝ) :
    ‖Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2) / originalComplexPartition944 Q b‖ =
      (‖b‖/b.re)^((Fintype.card ι:ℝ)/2) *
      (Real.exp (-originalRealQuadratic944 (b.re • Q) z/2)/originalGaussianPartition944 (b.re • Q)) := by
  obtain ⟨hC,hR⟩:=originalComplexPartitionCompare944 Q hQ b hb
  have hG:=originalGaussianPartitionPositive944 (b.re • Q) (originalPositiveCovarianceScale944 hQ hb)
  rw [←hR,norm_div,Complex.norm_exp]
  have hq:originalRealQuadratic944 (b.re • Q) z=b.re*originalRealQuadratic944 Q z:=by
    simp [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [hq]
  have e:(-b*(originalRealQuadratic944 Q z:ℂ)/2).re=- (b.re*originalRealQuadratic944 Q z)/2:=by
    simp [Complex.div_ofNat_re,Complex.mul_re]
  rw [e]
  field_simp [hG.ne',hC.ne'] <;> ring

/-- The actual admissible complex strip incurs only the explicitly
stated volume-coordinate factor; no modulus per bond is added. -/
theorem originalComplexCoverFactor944 (b:ℂ) (hb:0<b.re) {D t:ℝ} (hD:0≤D)
    (hstrip:|b.im|/b.re ≤ 6/t^30) :
    (‖b‖/b.re)^(D/2) ≤ Real.exp (9*D/t^60) := by
  have hn:0<‖b‖:=norm_pos_iff.mpr fun h=>by simp [h] at hb
  have hx:0≤(b.im/b.re)^2:=sq_nonneg _
  have hab:(b.im/b.re)^2 ≤ (6/t^30)^2:=by
    have h:|b.im/b.re|≤6/t^30:=by simpa [abs_div,abs_of_pos hb] using hstrip
    rw [←sq_abs (b.im/b.re)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have e:(‖b‖/b.re)^2 = 1+(b.im/b.re)^2:=by
    rw [div_pow,Complex.sq_norm,Complex.normSq_apply]
    field_simp [hb.ne'] <;> ring
  have hl:0<‖b‖/b.re:=div_pos hn hb
  have hlog:Real.log (‖b‖/b.re) ≤ (b.im/b.re)^2/2 := by
    have h:=Real.log_le_sub_one_of_pos (show 0<1+(b.im/b.re)^2 by positivity)
    rw [←e,Real.log_pow] at h
    norm_num at h
    linarith
  rw [Real.rpow_def_of_pos hl]
  apply Real.exp_le_exp.mpr
  have h1:=mul_le_mul_of_nonneg_right hlog (show 0≤D/2 by positivity)
  have h2:=mul_le_mul_of_nonneg_right hab (show 0≤D/4 by positivity)
  have e2:(6/t^30)^2=36/t^60 :=by rw [div_pow,←pow_mul]; norm_num
  rw [e2] at h2
  calc
    _≤(b.im/b.re)^2/2*(D/2):=h1
    _=(b.im/b.re)^2*(D/4):=by ring
    _≤(36/t^60)*(D/4):=h2
    _=9*D/t^60:=by ring
#print axioms originalComplexDensityMagnitude944
#print axioms originalComplexCoverFactor944

#print axioms originalCommonComplexChange944
#print axioms originalComplexDiagonal944
#print axioms originalComplexDiagonalNorm944
#print axioms originalComplexPartitionCompare944
end
end XuGap
