import XuGap.ActualPointOriginRow
import XuGap.ActualScaledPointSample
import XuGap.ActualOriginalRowModelFromRaw
import XuGap.ActualNativeEq15ScaledRead
noncomputable section
open Set MeasureTheory Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
namespace ActualUltraPreHilbert
omit [CompleteSpace H] in
theorem actualEnergyWindow_core_coe (e:ℝ) (he:0≤e) (j:ℕ) (u:H) :
    (actualRawWindowCore S e j u:H)=actualEnergyWindow S e j u := by
  rw [actualEnergyWindow_eq S e he j]
  unfold actualRawWindowCore
  by_cases hj:j=0 <;> simp [hj,originalSmoothCut]

omit [CompleteSpace H] in
theorem actualEnergyWindow_inner (e:ℝ) (he:0≤e) (j:ℕ) (u v:H) :
    ⟪actualEnergyWindow S e j u,v⟫_ℂ=⟪u,actualEnergyWindow S e j v⟫_ℂ := by
  rw [actualEnergyWindow_eq S e he j]
  by_cases hj:j=0
  · rw [if_pos hj,sub_zero,(S.cut_band _).hermitian]
  · rw [if_neg hj,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
      (S.cut_band _).hermitian,(S.cut_band _).hermitian]

omit [CompleteSpace H] in
theorem actualWindow_move_commute (e:ℝ) (j:ℕ) (x:Momentum) :
    Commute (S.move x) (actualEnergyWindow S e j) := by
  change S.read _ * S.read _=S.read _*S.read _
  rw [← S.mul (translationWave_bounded _) (actualEnergyWindowSymbol_bounded _ _),
      ← S.mul (actualEnergyWindowSymbol_bounded _ _) (translationWave_bounded _)]
  exact congrArg S.read (funext fun p=>mul_comm _ _)

theorem actualPointWindow_shift (i:ι) (e E:ℝ) (j k:ℕ) (a:ℂ) (x:Momentum) :
    actualWindowWave S e j x*(a • physicalPoint (X.fields.form i) E 0)*
      actualWindowWave S e k (-x) =
    a • (actualEnergyWindow S e j*physicalPoint (X.fields.form i) E (e⁻¹ • x)*actualEnergyWindow S e k) := by
  rw [actualPhysicalPoint_transport X i E (e⁻¹ • x),JointSpectrum.transport_apply]
  unfold actualWindowWave
  rw [(actualWindow_move_commute (S:=S) e j (e⁻¹ • x)).eq]
  simp only [smul_neg,mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem actualPointWindow_sample (i:ι) (e E:ℝ) (he:0<e) (hE:0≤E) (j k:ℕ)
    (hj:e*(j+2)≤E) (hk:e*(k+2)≤E) (a:ℂ)
    (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (v:H) :
    (∫ x,f x • (actualWindowWave S e j x*(a • physicalPoint (X.fields.form i) E 0)*
      actualWindowWave S e k (-x))) v =
    actualEnergyWindow S e j ((a • (X.fields.smear i (actualScaleProfile e f)).act)
      (actualRawWindowCore S e k v)) := by
  let Y (x:Momentum):=actualWindowWave S e j x*(a • physicalPoint (X.fields.form i) E 0)*actualWindowWave S e k (-x)
  have hY : Continuous Y :=
    ((actualWindowWave_cont S e he.le j).mul continuous_const).mul
      ((actualWindowWave_cont S e he.le k).comp continuous_neg)
  have hM (x:Momentum) : ‖Y x‖≤‖a • physicalPoint (X.fields.form i) E 0‖ := by
    exact (norm_mul_le _ _).trans (by
      exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (actualWindowWave_contract S e j x))) (actualWindowWave_contract S e k (-x))
        (norm_nonneg _) (norm_nonneg _) |>.trans (by simp))
  have hi:=smear_integrable volume f hY hM
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(∫ x,f x • Y x) v⟫_ℂ=_
  rw [ContinuousLinearMap.integral_apply hi]
  have hiv : Integrable (fun x=> (f x • Y x) v) := (ContinuousLinearMap.apply ℂ H v).integrable_comp hi
  rw [← integral_inner hiv]
  let w:=actualEnergyWindow S e j u
  let y:=actualEnergyWindow S e k v
  have h1 : (S.input E).includeBand w=actualRawWindowCore S e j u := by
    apply Subtype.ext
    change S.cut E w=_
    rw [actualEnergyWindow_core_coe e he.le j u,← ContinuousLinearMap.mul_apply,actualEnergyWindow_inside S e E he.le j hj]
  have h2 : (S.input E).includeBand y=actualRawWindowCore S e k v := by
    apply Subtype.ext
    change S.cut E y=_
    rw [actualEnergyWindow_core_coe e he.le k v,← ContinuousLinearMap.mul_apply,actualEnergyWindow_inside S e E he.le k hk]
  have h:=actualScaledPoint_sample X i he hE f hf w y
  rw [h1,h2] at h
  have hc : (actualRawWindowCore S e j u:H)=w:=actualEnergyWindow_core_coe e he.le j u
  rw [hc] at h
  rw [← actualEnergyWindow_inner e he.le j,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,← h]
  have hcont : Continuous (fun x:Momentum=>physicalPoint (X.fields.form i) E (e⁻¹ • x)) :=
    (actualPhysicalPoint_cont X i hE).comp (continuous_const.smul continuous_id)
  have hP:=smear_integrable volume f hcont (fun x=>physicalPoint_bound (X.fields.form i) hE (e⁻¹ • x))
  have hPV : Integrable (fun x=>(f x • physicalPoint (X.fields.form i) E (e⁻¹ • x)) y) :=
    (ContinuousLinearMap.apply ℂ H y).integrable_comp hP
  rw [ContinuousLinearMap.integral_apply hP,← integral_inner hPV,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold Y
  rw [actualPointWindow_shift X i e E j k a x]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,
    actualEnergyWindow_inner e he.le j,w,y]
  rw [map_smul,inner_smul_right]
  ring_nf

theorem actualPointGrowth_rawEq13 (e:ℕ→ℝ) (he:∀ n,0<e n) (i:ι)
    (a:ℕ→ℂ) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (d:ℕ) {C:ℝ} (hC:0≤C)
    (h:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤
      C*(1+(j:ℝ)+k)^d) :
    ActualRawEq13 S e (actualScaledReadF X e i f a) d := by
  intro N
  let K:=9^N*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) N f
  have hb:0≤blockTest volume (axis 0) N f := by
    unfold blockTest
    exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hK:0≤K:=mul_nonneg (mul_nonneg (by positivity) (weightIntegral_nonneg _)) hb
  refine ⟨K*C,mul_nonneg hK hC,fun n j k v=>?_⟩
  let E:=e n*(2+(j:ℝ)+k)
  let D:=a n • physicalPoint (X.fields.form i) E 0
  let Y (x:Momentum):=actualWindowWave S (e n) j x*D*actualWindowWave S (e n) k (-x)
  have hj:e n*(j+2)≤E:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (he n).le
  have hk:e n*(k+2)≤E:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (he n).le
  change ‖actualEnergyWindow S (e n) j ((a n • (X.fields.smear i (actualScaleProfile (e n) f)).act) (actualRawWindowCore S (e n) k v))‖≤_
  have hE:0≤E:=mul_nonneg (he n).le (by positivity)
  rw [← actualPointWindow_sample X i (e n) E (he n) hE j k hj hk (a n) f hf v]
  have hh:=actualWindowWave_schwartz S (e n) (he n) j k D f N
  change (1+|(j:ℝ)-k|)^N*‖∫ x,f x • Y x‖≤K*‖D‖ at hh
  have hnorm : ‖∫ x,f x • Y x‖≤(K*C)*(1+(j:ℝ)+k)^d/(1+|(j:ℝ)-k|)^N := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact hh.trans ((mul_le_mul_of_nonneg_left (h n j k) hK).trans_eq (by ring))
  exact (∫ x,f x • Y x).le_of_opNorm_le hnorm v

#print axioms XuGap.ActualUltraPreHilbert.actualEnergyWindow_core_coe
#print axioms XuGap.ActualUltraPreHilbert.actualEnergyWindow_inner
#print axioms XuGap.ActualUltraPreHilbert.actualWindow_move_commute
#print axioms XuGap.ActualUltraPreHilbert.actualPointWindow_shift
#print axioms XuGap.ActualUltraPreHilbert.actualPointWindow_sample
#print axioms XuGap.ActualUltraPreHilbert.actualPointGrowth_rawEq13
end ActualUltraPreHilbert
end XuGap
