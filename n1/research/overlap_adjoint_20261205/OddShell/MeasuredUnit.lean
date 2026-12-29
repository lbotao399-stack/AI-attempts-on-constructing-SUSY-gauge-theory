import XuGap.ScalarSource
import XuGap.IdentitySmear
import XuGap.WeightVacuum
import XuGap.SliceReading
import XuGap.CenteredReading

/-! Normalization on compact complex tests from the point unit on the same vacuum. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

theorem scalar_source_unit {s one : V} (X : ScalarSource C s one) :
    C.normalizedUnit one := by
  intro f hf
  obtain ⟨a,ha⟩ := X.constant (C.test f).1
  obtain ⟨b,hb⟩ := X.constant (C.test f).2
  let c := a + Complex.I * b
  have hc : C.readTest false f one = c • 1 := by
    simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,ha,hb,
      smul_smul,← add_smul,c]
  have hv (x : Momentum) : J.translate x Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (Z.move_vac x)
  have ht (x : Momentum) :
      (Z.fields.form (C.label false one)).read x Z.fields.vacuum Z.fields.vacuum = 1 := by
    rw [← Z.read_origin,hv,← C.even_entry X.identity.1]
    exact X.one_mean
  have h := Z.fields.sample (C.label false one) f hf Z.fields.vacuum Z.fields.vacuum
  have h0 : (Z.fields.smear (C.label false one) f).act = c • 1 :=
    (C.sample f hf false one).symm.trans hc
  rw [h0] at h
  have h1 : c = ∫ x, f x := by
    simpa [ht,inner_smul_right,inner_self_eq_norm_sq_to_K,Z.fields.normalized] using h
  rw [hc,h1]

#print axioms XuGap.NativeSchwartz.scalar_source_unit
end XuGap.NativeSchwartz
