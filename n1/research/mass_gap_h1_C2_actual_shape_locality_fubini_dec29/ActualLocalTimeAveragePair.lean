import XuGap.ActualShapeInner
import XuGap.ActualUnitTimeLinear
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H}
 (A B:Module.End ℂ S.resolution.smooth)
 (U U' V V':ℝ→Module.End ℂ S.resolution.smooth)
 (f g:TimeTest) (ε:ℂ)
 (hA:∀ v,(A v:H)=∫ t:ℝ,f t • (U t v:H))
 (hB:∀ v,(B v:H)=∫ s:ℝ,g s • (V s v:H))
 (hAI:∀ v,Integrable (fun t:ℝ=>f t • (U t v:H)))
 (hBI:∀ v,Integrable (fun s:ℝ=>g s • (V s v:H)))
 (hAdjU:∀ t (u v:S.resolution.smooth),⟪(u:H),(U t v:H)⟫_ℂ=⟪(U' t u:H),(v:H)⟫_ℂ)
 (hAdjV:∀ s (u v:S.resolution.smooth),⟪(u:H),(V s v:H)⟫_ℂ=⟪(V' s u:H),(v:H)⟫_ℂ)
 (hCU':∀ u,Continuous (fun t:ℝ=>(U' t u:H)))
 (hCV':∀ u,Continuous (fun s:ℝ=>(V' s u:H)))
 (hCU:∀ u,Continuous (fun t:ℝ=>(U t u:H)))
 (hCV:∀ u,Continuous (fun s:ℝ=>(V s u:H)))
 (hBU':∀ u,∃ M:ℝ,0≤M∧∀ t,‖(U' t u:H)‖≤M)
 (hBV':∀ u,∃ M:ℝ,0≤M∧∀ s,‖(V' s u:H)‖≤M)
 (hBU:∀ u,∃ M:ℝ,0≤M∧∀ t,‖(U t u:H)‖≤M)
 (hBV:∀ u,∃ M:ℝ,0≤M∧∀ s,‖(V s u:H)‖≤M)
 (hloc:∀ t s,f t≠0→g s≠0→U t*V s=ε • (V s*U t))
include hA hB hAI hBI hAdjU hAdjV hCU' hCV' hCU hCV hBU' hBV' hBU hBV hloc in
theorem actualLocalTimeAverage_pair:A*B=ε • (B*A):=by
  apply LinearMap.ext
  intro v
  apply actualSmoothCore_inner_ext S
  intro u
  let P (t s:ℝ):=f t*(g s*⟪(U' t u:H),(V s v:H)⟫_ℂ)
  let Q (t s:ℝ):=f t*(g s*⟪(V' s u:H),(U t v:H)⟫_ℂ)
  obtain ⟨MU,hMU,hU⟩:=hBU' u
  obtain ⟨MV,hMV,hV⟩:=hBV v
  obtain ⟨NU,hNU,hU'⟩:=hBU v
  obtain ⟨NV,hNV,hV'⟩:=hBV' u
  have hPI:Integrable (Function.uncurry P) (volume.prod volume):=by
    have hc:Continuous (Function.uncurry P):=(f.continuous.comp continuous_fst).mul
      ((g.continuous.comp continuous_snd).mul (((hCU' u).comp continuous_fst).inner ((hCV v).comp continuous_snd)))
    refine ((f.integrable.norm.mul_prod g.integrable.norm).mul_const (MU*MV)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun z=>?_)
    change ‖f z.1*(g z.2*⟪(U' z.1 u:H),(V z.2 v:H)⟫_ℂ)‖≤_
    rw [norm_mul,norm_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hU z.1) (hV z.2) (norm_nonneg _) hMU)) (norm_nonneg _)) (norm_nonneg _)
  have hQI:Integrable (Function.uncurry Q) (volume.prod volume):=by
    have hc:Continuous (Function.uncurry Q):=(f.continuous.comp continuous_fst).mul
      ((g.continuous.comp continuous_snd).mul (((hCV' u).comp continuous_snd).inner ((hCU v).comp continuous_fst)))
    refine ((f.integrable.norm.mul_prod g.integrable.norm).mul_const (NV*NU)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun z=>?_)
    change ‖f z.1*(g z.2*⟪(V' z.2 u:H),(U z.1 v:H)⟫_ℂ)‖≤_
    rw [norm_mul,norm_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hV' z.2) (hU' z.1) (norm_nonneg _) hNV)) (norm_nonneg _)) (norm_nonneg _)
  have he (t s:ℝ):P t s=ε*Q t s:=by
    unfold P Q
    by_cases ht:f t=0
    · simp [ht]
    by_cases hs:g s=0
    · simp [hs]
    have hh:=congrArg (fun C:Module.End ℂ S.resolution.smooth=>⟪(u:H),(C v:H)⟫_ℂ) (hloc t s ht hs)
    simp only [Module.End.mul_apply,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right] at hh
    rw [hAdjU t u (V s v),hAdjV s u (U t v)] at hh
    rw [hh]
    ring
  rw [Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,Submodule.coe_smul,inner_smul_right]
  calc
    _=∫ t:ℝ,∫ s:ℝ,P t s:=by
      rw [hA,←integral_inner (hAI (B v))]
      apply integral_congr_ae
      filter_upwards with t
      rw [inner_smul_right,hAdjU,hB,←integral_inner (hBI v)]
      unfold P
      simp_rw [inner_smul_right,integral_const_mul]
    _=ε*(∫ t:ℝ,∫ s:ℝ,Q t s):=by simp_rw [he,integral_const_mul]
    _=ε*(∫ s:ℝ,∫ t:ℝ,Q t s):=by rw [integral_integral_swap hQI]
    _=_:=by
      congr 1
      rw [hB,←integral_inner (hBI (A v))]
      apply integral_congr_ae
      filter_upwards with s
      rw [inner_smul_right,hAdjV,hA,←integral_inner (hAI v)]
      unfold Q
      simp_rw [inner_smul_right]
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring
#print axioms XuGap.actualLocalTimeAverage_pair
end XuGap
