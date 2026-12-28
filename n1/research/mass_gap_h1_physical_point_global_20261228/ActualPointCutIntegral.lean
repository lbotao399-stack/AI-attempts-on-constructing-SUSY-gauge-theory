import XuGap.ActualPhysicalPointSample
import XuGap.RealCutoff
noncomputable section
open MeasureTheory Topology Filter
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
def actualPointCutIntegrand (i:ι) (r b c E:ℝ) (a:ℂ) (x:Momentum) :=
  S.cut b*(a • physicalPoint (X.fields.form i) E (r • x))*S.cut c
def actualPointCutIntegral (i:ι) (r b c E:ℝ) (a:ℂ) (f:SpaceTest) : H→L[ℂ] H :=
  ∫ x,f x • actualPointCutIntegrand X i r b c E a x

theorem actualPointCutIntegrand_cont (i:ι) (r b c E:ℝ) (hE:0≤E) (a:ℂ) :
    Continuous (actualPointCutIntegrand X i r b c E a) := by
  unfold actualPointCutIntegrand
  exact (continuous_const.mul (continuous_const.smul
    ((actualPhysicalPoint_cont X i hE).comp (continuous_const.smul continuous_id)))).mul continuous_const

theorem actualPointCutIntegrand_norm (i:ι) (r b c E:ℝ) (a:ℂ) (x:Momentum) :
    ‖actualPointCutIntegrand X i r b c E a x‖≤‖a • physicalPoint (X.fields.form i) E 0‖ := by
  unfold actualPointCutIntegrand
  rw [actualPhysicalPoint_transport X i E (r • x)]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (S.cut_band c).contraction).trans ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band b).contraction).trans ?_)
  rw [← map_smul]
  exact S.transport_bound (r • x) (a • physicalPoint (X.fields.form i) E 0)

theorem actualPointCutIntegral_integrable (i:ι) (r b c E:ℝ) (hE:0≤E) (a:ℂ) (f:SpaceTest) :
    Integrable (fun x=>f x • actualPointCutIntegrand X i r b c E a x) :=
  smear_integrable volume f (actualPointCutIntegrand_cont X i r b c E hE a)
    (actualPointCutIntegrand_norm X i r b c E a)

theorem actualPointCutIntegral_bound (i:ι) (r b c E:ℝ) (a:ℂ) (f:SpaceTest) :
    ‖actualPointCutIntegral X i r b c E a f‖≤(∫ x,‖f x‖)*‖a • physicalPoint (X.fields.form i) E 0‖ :=
  convolution_L1 volume f f.integrable (actualPointCutIntegrand_norm X i r b c E a)

theorem actualPointCutIntegrand_change (i:ι) (r b c E E':ℝ) (hb:b≤E) (hc:c≤E) (h:E≤E')
    (a:ℂ) (x:Momentum) :
    actualPointCutIntegrand X i r b c E' a x=actualPointCutIntegrand X i r b c E a x := by
  unfold actualPointCutIntegrand
  rw [← physicalPoint_nested (X.fields.form i) h]
  simp only [mul_smul_comm,smul_mul_assoc]
  have hh : S.cut b*(S.cut E*physicalPoint (X.fields.form i) E' (r • x)*S.cut E)*S.cut c =
      S.cut b*physicalPoint (X.fields.form i) E' (r • x)*S.cut c := by
    rw [← mul_assoc (S.cut b),← mul_assoc (S.cut b),S.nested hb,mul_assoc (S.cut b),mul_assoc (S.cut b),
      mul_assoc (physicalPoint _ _ _),S.larger _ _ hc,mul_assoc]
  rw [hh]

theorem actualPointCutIntegral_change (i:ι) (r b c E E':ℝ) (hb:b≤E) (hc:c≤E) (h:E≤E')
    (a:ℂ) (f:SpaceTest) :
    actualPointCutIntegral X i r b c E' a f=actualPointCutIntegral X i r b c E a f := by
  unfold actualPointCutIntegral
  simp_rw [actualPointCutIntegrand_change X i r b c E E' hb hc h a]

theorem actualPointCutIntegral_left (i:ι) (r b c E b':ℝ) (hE:0≤E) (hb:b'≤b) (a:ℂ) (f:SpaceTest) :
    S.cut b'*actualPointCutIntegral X i r b c E a f=actualPointCutIntegral X i r b' c E a f := by
  let M: (H→L[ℂ] H)→L[ℂ](H→L[ℂ] H):=ContinuousLinearMap.mul ℂ _ (S.cut b')
  change M (∫ x,f x • actualPointCutIntegrand X i r b c E a x)=_
  rw [← M.integral_comp_comm (actualPointCutIntegral_integrable X i r b c E hE a f)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  congr 1
  change S.cut b'*(S.cut b*(a • physicalPoint (X.fields.form i) E (r • x))*S.cut c)=_
  unfold actualPointCutIntegrand
  rw [← mul_assoc,← mul_assoc,S.nested hb]

theorem actualPointCutIntegral_right (i:ι) (r b c E c':ℝ) (hE:0≤E) (hc:c'≤c) (a:ℂ) (f:SpaceTest) :
    actualPointCutIntegral X i r b c E a f*S.cut c'=actualPointCutIntegral X i r b c' E a f := by
  let M: (H→L[ℂ] H)→L[ℂ](H→L[ℂ] H):=(ContinuousLinearMap.mul ℂ _).flip (S.cut c')
  change M (∫ x,f x • actualPointCutIntegrand X i r b c E a x)=_
  rw [← M.integral_comp_comm (actualPointCutIntegral_integrable X i r b c E hE a f)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  congr 1
  change (S.cut b*(a • physicalPoint (X.fields.form i) E (r • x))*S.cut c)*S.cut c'=_
  unfold actualPointCutIntegrand
  rw [mul_assoc _ (S.cut c),S.larger _ _ hc]

theorem actualPointCutIntegral_wave (i:ι) (r b c E:ℝ) (a:ℂ) (f:SpaceTest) :
    actualPointCutIntegral X i r b c E a f =
      ∫ x,f x • (S.bandWave b (r • x)*(a • physicalPoint (X.fields.form i) E 0)*S.bandWave c ((-r) • x)) := by
  unfold actualPointCutIntegral
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  unfold actualPointCutIntegrand
  rw [actualPhysicalPoint_transport X i E (r • x),JointSpectrum.transport_apply]
  unfold JointSpectrum.bandWave
  have hc:=S.U_cut (splitPosition (r • x)) b
  change Commute (S.move (r • x)) (S.cut b) at hc
  rw [hc.eq,neg_smul]
  simp only [mul_assoc,mul_smul_comm,smul_mul_assoc]

#print axioms XuGap.actualPointCutIntegrand_cont
#print axioms XuGap.actualPointCutIntegrand_norm
#print axioms XuGap.actualPointCutIntegral_integrable
#print axioms XuGap.actualPointCutIntegral_bound
#print axioms XuGap.actualPointCutIntegrand_change
#print axioms XuGap.actualPointCutIntegral_change
#print axioms XuGap.actualPointCutIntegral_left
#print axioms XuGap.actualPointCutIntegral_right
#print axioms XuGap.actualPointCutIntegral_wave
end XuGap
