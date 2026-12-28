import XuGap.PhysicalBand
import XuGap.RealCutoff
import XuGap.SchwartzBlock
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

theorem actualPhysicalPoint_transport (i : ι) (E : ℝ) (x : Momentum) :
    physicalPoint (X.fields.form i) E x = S.transport x (physicalPoint (X.fields.form i) E 0) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [S.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hh := S.move_inner (-x) u (physicalPoint (X.fields.form i) E 0 (S.move (-x) v))
  rw [neg_neg] at hh
  rw [← hh,physicalPoint_element,physicalPoint_element]
  have h (w : H) : (S.input E).includeBand (S.move (-x) w) =
      S.translate (-x) ((S.input E).includeBand w) := by
    apply Subtype.ext
    change S.cut E (S.move (-x) w)=S.move (-x) (S.cut E w)
    exact DFunLike.congr_fun (S.U_cut (splitPosition (-x)) E).eq.symm w
  rw [h,h]
  have q := X.translate i x (-x) ((S.input E).includeBand u) ((S.input E).includeBand v)
  simpa only [add_neg_cancel] using q.symm

theorem actualPhysicalPoint_cont (i : ι) {E : ℝ} (hE : 0≤E) :
    Continuous (physicalPoint (X.fields.form i) E) := by
  have h : physicalPoint (X.fields.form i) E = S.moving (physicalPoint (X.fields.form i) E 0) E 1 := by
    funext x
    rw [actualPhysicalPoint_transport X i E x]
    unfold JointSpectrum.moving
    rw [one_smul]
    congr 1
    exact (physicalPoint_nested (X.fields.form i) le_rfl 0).symm
  rw [h]
  exact (S.moving_regular (physicalPoint (X.fields.form i) E 0) hE 1).cont

theorem actualPhysicalPoint_sample_compact (i : ι) {E : ℝ} (hE : 0≤E)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum→ℂ)) (u v : H) :
    ⟪u, (∫ x, f x • physicalPoint (X.fields.form i) E x) v⟫_ℂ =
      ⟪((S.input E).includeBand u:H),
        ((X.fields.smear i f).act ((S.input E).includeBand v):H)⟫_ℂ := by
  have hi := smear_integrable volume f (actualPhysicalPoint_cont X i hE)
    (fun x => physicalPoint_bound (X.fields.form i) hE x)
  rw [ContinuousLinearMap.integral_apply hi]
  have hiv : Integrable (fun x => (f x • physicalPoint (X.fields.form i) E x) v) :=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp hi
  rw [← integral_inner hiv]
  rw [X.fields.sample i f hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element]

#print axioms XuGap.actualPhysicalPoint_transport
#print axioms XuGap.actualPhysicalPoint_cont
#print axioms XuGap.actualPhysicalPoint_sample_compact
end XuGap
