import XuGap.ActualScaledPointSample
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

theorem actualScaledVacuum_cut_bound (i : ι) {e E : ℝ} (he : 0<e) (hE : 0≤E)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f:Momentum→ℂ)) :
    ‖S.cut E ((X.fields.smear i (actualScaleProfile e f)).act X.fields.vacuum)‖≤
      (∫ x,‖f x‖)*‖physicalPoint (X.fields.form i) E 0 X.fields.vacuum‖ := by
  let Ω := X.fields.vacuum
  have hΩ : S.cut E Ω=Ω := by
    rw [← X.ground,← ContinuousLinearMap.mul_apply,S.larger _ _ hE,X.ground]
  have hV : (S.input E).includeBand Ω=Ω := Subtype.ext hΩ
  have h : S.cut E ((X.fields.smear i (actualScaleProfile e f)).act Ω) =
      (∫ x,f x • physicalPoint (X.fields.form i) E (e⁻¹ • x)) Ω := by
    apply ext_inner_left ℂ
    intro u
    rw [← (S.cut_band E).hermitian,actualScaledPoint_sample X i he hE f hf u Ω,hV]
    rfl
  rw [h]
  have hcont : Continuous (fun x:Momentum=>physicalPoint (X.fields.form i) E (e⁻¹ • x)) :=
    (actualPhysicalPoint_cont X i hE).comp (continuous_const.smul continuous_id)
  have hi := smear_integrable volume f hcont
    (fun x=>physicalPoint_bound (X.fields.form i) hE (e⁻¹ • x))
  rw [ContinuousLinearMap.integral_apply hi]
  apply convolution_L1 volume _ f.integrable
  intro x
  rw [actualPhysicalPoint_transport X i E,S.transport_apply]
  change ‖S.move (e⁻¹ • x) (physicalPoint (X.fields.form i) E 0 (S.move (-(e⁻¹ • x)) Ω))‖≤_
  have hvac : S.move (-(e⁻¹ • x)) (Ω:H)=Ω := S.fixed_of_ground X.ground (splitPosition (-(e⁻¹ • x)))
  rw [hvac]
  exact le_of_eq (S.unitary _ _)

#print axioms XuGap.actualScaledVacuum_cut_bound
end XuGap