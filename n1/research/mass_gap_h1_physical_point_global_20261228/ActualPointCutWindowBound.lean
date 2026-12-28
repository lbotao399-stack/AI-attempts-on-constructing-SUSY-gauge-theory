import XuGap.ActualPointCutIntegral
import XuGap.ActualPointOriginRow
import XuGap.ActualPointWindowEq13
noncomputable section
open MeasureTheory Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualPointWindow_change (i:ι) (e E E':ℝ) (he:0≤e) (j k:ℕ)
    (hj:e*(j+2)≤E) (hk:e*(k+2)≤E) (h:E≤E') (a:ℂ) (x:Momentum) :
    actualEnergyWindow S e j*(a • physicalPoint (X.fields.form i) E' x)*actualEnergyWindow S e k =
    actualEnergyWindow S e j*(a • physicalPoint (X.fields.form i) E x)*actualEnergyWindow S e k := by
  rw [← physicalPoint_nested (X.fields.form i) h]
  simp only [mul_smul_comm,smul_mul_assoc]
  congr 1
  rw [← mul_assoc (actualEnergyWindow S e j),← mul_assoc (actualEnergyWindow S e j),
      actualEnergyWindow_inside_right S e E he j hj,mul_assoc _ (S.cut E),
      actualEnergyWindow_inside S e E he k hk]

theorem actualPointCutWindow_integral (i:ι) (e b c E:ℝ) (he:0<e) (hE:0≤E) (j k:ℕ)
    (hjb:e*(j+2)≤b) (hkc:e*(k+2)≤c) (hb:b≤E) (hc:c≤E)
    (a:ℂ) (f:SpaceTest) :
    actualEnergyWindow S e j*actualPointCutIntegral X i e⁻¹ b c E a f*actualEnergyWindow S e k =
      ∫ x,f x • (actualWindowWave S e j x*
         (a • physicalPoint (X.fields.form i) (e*(2+(j:ℝ)+k)) 0)*actualWindowWave S e k (-x)) := by
  let M:=ContinuousLinearMap.mulLeftRight ℂ (H→L[ℂ] H) (actualEnergyWindow S e j) (actualEnergyWindow S e k)
  change M (∫ x,f x • actualPointCutIntegrand X i e⁻¹ b c E a x)=_
  rw [← M.integral_comp_comm (actualPointCutIntegral_integrable X i e⁻¹ b c E hE a f)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  congr 1
  change actualEnergyWindow S e j*(S.cut b*(a • physicalPoint (X.fields.form i) E (e⁻¹ • x))*S.cut c)*actualEnergyWindow S e k=_
  rw [← mul_assoc (actualEnergyWindow S e j),← mul_assoc (actualEnergyWindow S e j),
     actualEnergyWindow_inside_right S e b he.le j hjb,
     mul_assoc _ (S.cut c),actualEnergyWindow_inside S e c he.le k hkc]
  let E₀:=e*(2+(j:ℝ)+k)
  have hj:e*(j+2)≤E₀:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) k]) he.le
  have hk:e*(k+2)≤E₀:=mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) j]) he.le
  have hEq:
      actualEnergyWindow S e j*(a • physicalPoint (X.fields.form i) E (e⁻¹ • x))*actualEnergyWindow S e k =
      actualEnergyWindow S e j*(a • physicalPoint (X.fields.form i) E₀ (e⁻¹ • x))*actualEnergyWindow S e k := by
    rcases le_total E E₀ with h|h
    · exact (actualPointWindow_change X i e E E₀ he.le j k (hjb.trans hb) (hkc.trans hc) h a _).symm
    · exact actualPointWindow_change X i e E₀ E he.le j k hj hk h a _
  rw [hEq,ActualUltraPreHilbert.actualPointWindow_shift X i e E₀ j k a x]
  simp only [mul_smul_comm,smul_mul_assoc]

theorem actualPointCutWindow_bound (i:ι) (e b c E:ℝ) (he:0<e) (hE:0≤E) (j k:ℕ)
    (hjb:e*(j+2)≤b) (hkc:e*(k+2)≤c) (hb:b≤E) (hc:c≤E)
    (a:ℂ) (f:SpaceTest) (N d:ℕ) {C:ℝ} (_hC:0≤C)
    (h:‖a • physicalPoint (X.fields.form i) (e*(2+(j:ℝ)+k)) 0‖≤C*(1+(j:ℝ)+k)^d) :
    ‖actualEnergyWindow S e j*actualPointCutIntegral X i e⁻¹ b c E a f*actualEnergyWindow S e k‖≤
      (9^N*weightIntegral (volume:Measure Momentum)*blockTest volume (axis 0) N f*C)*
        (1+(j:ℝ)+k)^d/(1+|(j:ℝ)-k|)^N := by
  rw [actualPointCutWindow_integral X i e b c E he hE j k hjb hkc hb hc a f]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  refine (actualWindowWave_schwartz S e he j k _ f N).trans ?_
  have hb:0≤blockTest volume (axis 0) N f:=by
    unfold blockTest
    exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hW:=weightIntegral_nonneg (volume:Measure Momentum)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

#print axioms XuGap.actualPointWindow_change
#print axioms XuGap.actualPointCutWindow_integral
#print axioms XuGap.actualPointCutWindow_bound
end XuGap
