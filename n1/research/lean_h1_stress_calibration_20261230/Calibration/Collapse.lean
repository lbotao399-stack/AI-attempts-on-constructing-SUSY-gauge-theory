import Calibration.Ground
import Calibration.Columns

/-! The zero reciprocal coefficient forces scalar compact smears. It yields every normalization, including a nonzero one. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)

include P in
theorem zero_smears (h : weakNormalization C 0) (a : ι) {g : SpaceTest}
    (hg : HasCompactSupport ⇑g) :
    ∃ c : ℂ, (Z.fields.smear a g).act = c • (1 : Module.End ℂ J.resolution.smooth) := by
  have w := normalization_of_charge 0 ((current_limit_iff P 0).mpr h)
  obtain ⟨s,hs⟩ := cone_of_compact hg
  have e := w.exact_charge P hg hs
    ((le_max_left s 0).trans_lt (lt_add_one (max s 0)))
    (show 1 ≤ max s 0 + 1 by linarith [le_max_right s 0]) a 0
  rw [MultipletChart.measuredStress,chart_zero,ContinuumFields.raisedP_zero] at e
  apply scalar_of_energy Z a hg
  simpa only [sub_zero] using probeWord_commute e.symm

omit [MeasurableSpace Λ] in
theorem scalar_commutes (a : ι) (g : SpaceTest) (A : Module.End ℂ J.resolution.smooth)
    (h : ∃ c : ℂ, (Z.fields.smear a g).act = c • (1 : Module.End ℂ J.resolution.smooth)) :
    probeWord (Z.fields.smear a g).act A = 0 := by
  obtain ⟨c,hc⟩ := h
  rw [hc,probeWord_apply,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,sub_self,smul_zero]

include P in
theorem zero_all (h : weakNormalization C 0) (κ : ℝ) : weakNormalization C κ := by
  intro a g hg j u v ε hε b
  refine ⟨b,le_rfl,?_⟩
  have ha := zero_smears P h a hg
  rw [stressAction,momentumAction,scalar_commutes a g _ ha,scalar_commutes a g _ ha,dist_self]
  exact hε

include P in
theorem choose_nonzero {κ : ℝ} (h : weakNormalization C κ) :
    ∃ k : ℝ, k ≠ 0 ∧ weakNormalization C k := by
  by_cases hk : κ = 0
  · subst κ
    exact ⟨1,one_ne_zero,zero_all P h 1⟩
  exact ⟨κ,hk,h⟩

#print axioms XuGap.Calibration.zero_smears
#print axioms XuGap.Calibration.scalar_commutes
#print axioms XuGap.Calibration.zero_all
#print axioms XuGap.Calibration.choose_nonzero

end XuGap.Calibration
