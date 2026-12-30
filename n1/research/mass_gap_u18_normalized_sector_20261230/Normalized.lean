import PhysicalSector.Charge
import XuGap.TranslationLimit

/-! The original translation test uses a derivative of the step at
time scale one. The model uses the normalized fixed time bump.
Compare the two on the full smooth domain before taking band limits. -/
noncomputable section
open Filter MeasureTheory Topology XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace
namespace PhysicalSector

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

theorem conserved (κ : ℝ) : F.stressConserved (fzStress F κ) := by
  intro j
  simp only [upperStress, map_smul, Complex.ofReal_mul, mul_smul,
    ← Finset.smul_sum]
  simp only [F.axis_eval, ← currentPartial_apply, current_conservation, smul_zero]

set_option synthInstance.maxHeartbeats 150000 in
theorem same_stress (κ : ℝ) (j k : HookIdx) (f : HookFn) (hf : HasCompactSupport f.val) :
    C.stressTwo (fzStress F κ) j k f = stressForm C κ j k f := by
  rw [MultipletChart.stressTwo, upperStress, map_smul, LinearMap.smul_apply,
    C.onHooks_sample _ hf, stressForm, LinearMap.smul_apply, chart_core C _ f hf, Complex.coe_smul]
  rfl

theorem fixed_stress_test {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {K : Set Momentum}
    (B : RaisedStress Y K)
    {r : ℝ} (hr : 1 ≤ r) (ha : apart (hookShell r) K) (j : HookIdx) :
    B.T j 0 (fixedWindow r) = B.T j 0 (fixedProfile r) := by
  have pos := zero_lt_one.trans_le hr
  refine B.profile_fixed hr ha (h := fixedTime) fixedTimeBump.contDiff_normed
    (fun s hs => ?_) fixedTimeBump.integral_normed
    (φ := fun y => hookWall (r⁻¹ • y)) (fun y hy => ?_) (fun y hy => ?_) (fun x => ?_) j
  · by_contra e
    exact (not_le.mpr hs) (abs_le.mpr (fixed_support hr (show s ∈ Function.support fixedTime from e)))
  · apply hookWall.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ pos]
    change _ ≤ r * 2
    rwa [mul_comm r]
  · apply hookWall.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ pos]
    change r * 3 ≤ _
    rwa [mul_comm r]
  · rw [fixedWindow, ordinary_value, hookChi_apply]

theorem same_probe (par : testParity C) (κ : ℝ) (a : ι) (g : SpaceTest)
    (hg : HasCompactSupport ⇑g) (j : HookIdx) :
    ∀ᶠ r : ℝ in atTop, C.measuredStress (fzStress F κ) a g j r = stressAction C κ a g j r := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), hookShell_eventual hg] with r hr ha
  rw [MultipletChart.measuredStress, same_stress C κ j 0 _ (fixedProfile_compact hr)]
  exact (fixed_stress_test (measuredProbe C par κ a g hg) hr ha j).symm

open GoT GoT.Ward
variable {T : Theory} {M : Model T} {ξ w : ℂ}

theorem normalized (h : SYM T) (a : Matched M ξ w) (par : testParity M.C) :
    StressNormalization M.C (fzStress M.F (2 * M.c)) := by
  refine ⟨fun x y f => fz_even M.F _ f x y, conserved _, ?_⟩
  intro i g hg j d _ x y
  apply tendsto_const_nhds.congr'
  have e := (same_probe M.C par (2 * M.c) i g hg j).and (eventually_equal h a i g hg j)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually e] with n hn
  rw [hn.1, hn.2]
  rfl

#print axioms PhysicalSector.conserved
#print axioms PhysicalSector.same_stress
#print axioms PhysicalSector.fixed_stress_test
#print axioms PhysicalSector.same_probe
#print axioms PhysicalSector.normalized
end PhysicalSector
