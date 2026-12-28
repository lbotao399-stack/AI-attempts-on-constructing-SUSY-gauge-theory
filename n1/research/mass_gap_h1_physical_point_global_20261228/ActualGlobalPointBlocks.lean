import XuGap.ActualGlobalPointBlockTail
import XuGap.ActualScaledPointSample
noncomputable section
open Set MeasureTheory Topology Filter
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
namespace ActualUltraPreHilbert
variable (e:ℕ→ℝ) (he:∀ n,0<e n) (a:ℕ→ℂ) (i:ι) (f:SpaceTest)
variable (d:ℕ) {C:ℝ} (hC:0≤C)
variable (h:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤C*(1+(j:ℝ)+k)^d)

include he hC h in
def actualGlobalPointBlocks : NativeCutBlocks S e where
  data:=actualGlobalPointBlock X e a i f
  size:=actualGlobalPointBlock_size X e a i f d h
  left:=fun l m n=>actualGlobalPointBlock_leftNest X e he a i f (l:=l) (k:=l) le_rfl m n
  left_nest:=fun hl m n=>actualGlobalPointBlock_leftNest X e he a i f hl m n
  right:=by
    intro l m k hk n
    exact actualGlobalPointBlock_rightNest X e he a i f l hk n
  tail:=actualGlobalPointBlock_tail X e he a i f d hC h

def actualGlobalOriginArray (l m n:ℕ):H→L[ℂ] H :=
  a n • physicalPoint (X.fields.form i) (e n*(2+(l:ℝ)+m)) 0

include he hC h in
theorem actualGlobalPointBlocks_tested (l m n:ℕ) :
    (actualGlobalPointBlocks X e he a i f d hC h).data l m n=
      ∫ x,f x • (S.bandWave (e n*l) ((e n)⁻¹ • x)*
        actualGlobalOriginArray X e a i l m n*S.bandWave (e n*m) (-(e n)⁻¹ • x)) := by
  exact actualPointCutIntegral_wave X i _ _ _ _ _ _

include he in
theorem actualGlobalPointBlock_compact (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (l m n:ℕ) (v:H) :
    actualGlobalPointBlock X e a i f l m n v =
      originalNativeFieldBlock S e (actualScaledReadF X e i f a) l m n v := by
  let en:=e n
  let b:=en*l
  let c:=en*m
  let E:=en*(2+(l:ℝ)+m)
  have hE:0≤E:=mul_nonneg (he n).le (by positivity)
  have hb:b≤E:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (he n).le
  have hc:c≤E:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) l]) (he n).le
  let Y x:=actualPointCutIntegrand X i en⁻¹ b c E (a n) x
  have hi:=actualPointCutIntegral_integrable X i en⁻¹ b c E hE (a n) f
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(∫ x,f x • Y x) v⟫_ℂ=
    ⟪u,S.cut b ((a n • (X.fields.smear i (actualScaleProfile en f)).act) (originalSmoothCut S c v))⟫_ℂ
  rw [ContinuousLinearMap.integral_apply hi]
  have hiv:Integrable (fun x=>(f x • Y x) v):=(ContinuousLinearMap.apply ℂ H v).integrable_comp hi
  rw [← integral_inner hiv]
  let y:=S.cut c v
  let w:=S.cut b u
  have h1:(S.input E).includeBand w=originalSmoothCut S b u:=S.include_twice hb u
  have h2:(S.input E).includeBand y=originalSmoothCut S c v:=S.include_twice hc v
  have h:=actualScaledPoint_sample X i (he n) hE f hf w y
  rw [h1,h2] at h
  change ⟪w,(∫ x,f x • physicalPoint (X.fields.form i) E (en⁻¹ • x)) y⟫_ℂ=
    ⟪w,((X.fields.smear i (actualScaleProfile en f)).act (originalSmoothCut S c v):H)⟫_ℂ at h
  rw [← (S.cut_band b).hermitian,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,← h]
  have hcont:Continuous (fun x:Momentum=>physicalPoint (X.fields.form i) E (en⁻¹ • x)):=
    (actualPhysicalPoint_cont X i hE).comp (continuous_const.smul continuous_id)
  have hP:=smear_integrable volume f hcont (fun x=>physicalPoint_bound (X.fields.form i) hE (en⁻¹ • x))
  have hPV:Integrable (fun x=>(f x • physicalPoint (X.fields.form i) E (en⁻¹ • x)) y):=
    (ContinuousLinearMap.apply ℂ H y).integrable_comp hP
  rw [ContinuousLinearMap.integral_apply hP,← integral_inner hPV,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold Y actualPointCutIntegrand
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_smul_right,map_smul,(S.cut_band b).hermitian,w,y]
  ring_nf

include he hC h in
theorem actualGlobalPointBlocks_compact (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (l m n:ℕ) (v:H) :
    (actualGlobalPointBlocks X e he a i f d hC h).data l m n v =
      originalNativeFieldBlock S e (actualScaledReadF X e i f a) l m n v :=
  actualGlobalPointBlock_compact X e he a i f hf l m n v

#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlocks
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlocks_tested
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlock_compact
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointBlocks_compact
end ActualUltraPreHilbert
end XuGap
