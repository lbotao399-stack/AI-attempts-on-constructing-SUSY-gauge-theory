import D4Bridge.SlotMeasurements
import D4Bridge.CurrentNormalization
import XuGap.TranslationProfiles

/-! Compare the fixed smooth time window with the continuum profile only after insertion into a compactly supported commutator. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


theorem current_profile (par : testParity C) (κ : ℝ) (a : ι) (g : SpaceTest)
    (hg : HasCompactSupport ⇑g) :
    ∀ᶠ r in atTop, ∀ j, stressAction C κ a g j r = C.measuredStress (fzStress F κ) a g j r := by
  filter_upwards [eventually_ge_atTop 1,hookShell_eventual hg] with r h1 hs
  have hp : 0 < r := by linarith
  intro j
  rw [MultipletChart.measuredStress,native_current C κ _ _ (fixedProfile_compact h1)]
  refine (measuredProbe C par κ a g hg).profile_fixed h1 hs fixedTimeBump.contDiff_normed
    ?_ fixedTimeBump.integral_normed (φ := fun y => hookWall (r⁻¹ • y)) ?_ ?_ (f := fixedWindow r) ?_ j
  · intro t ht
    by_contra h
    exact (not_le.mpr ht) (abs_le.mpr (fixed_support h1 (show t ∈ Function.support fixedTime from h)))
  · intro y hy
    apply hookWall.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp]
    change _ ≤ r * 2
    rwa [mul_comm r]
  · intro y hy
    apply hookWall.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp]
    change r * 3 ≤ _
    rwa [mul_comm r]
  · intro x
    rw [fixedWindow,ordinary_value,hookChi_apply]
    rfl

theorem translation_of_words (par : testParity C) (κ : ℝ) (hw : weakNormalization C κ) :
    C.translationLimit (fzStress F κ) := by
  intro a g hg j d _ x y
  have e := (current_profile par κ a g hg).and (ordinary_fixed C κ (weak_ordinary C par κ hw) a g hg)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually e] with n hn
  rw [← hn.1 j, hn.2 j]
  rfl

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R)

include P in
theorem current_limit_iff (κ : ℝ) :
    C.translationLimit (fzStress F κ) ↔ weakNormalization C κ := by
  let par := labels_parity P.label
  refine ⟨?_,translation_of_words par κ⟩
  intro h a g hg j u v ε hε b
  obtain ⟨r,hr⟩ := cone_of_compact hg
  obtain ⟨t,ht,hb,hk,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop b).and ((eventually_gt_atTop r).and (current_profile par κ a g hg)))).exists
  refine ⟨t,hb,?_⟩
  rw [he j, (normalization_of_charge κ h).exact_charge P hg hr hk ht a j]
  exact (dist_self _).trans_lt hε

#print axioms XuGap.NativeSchwartz.current_profile
#print axioms XuGap.NativeSchwartz.translation_of_words
#print axioms XuGap.NativeSchwartz.current_limit_iff
end XuGap.NativeSchwartz
