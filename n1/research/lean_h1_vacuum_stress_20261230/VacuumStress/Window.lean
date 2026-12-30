import VacuumStress.Tests

/-! A same-radius version of D4Bridge.CurrentProfile.current_profile. It applies to the original fixedWindow even when the compact test is changed at every step. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

theorem current_inside (par : testParity C) (κ : ℝ) (a : ι) {g : SpaceTest}
    (hg : HasCompactSupport ⇑g) {s r : ℝ} (h1 : 1 ≤ r)
    (hk : tsupport g ⊆ localCone s) (h : s < r) :
    ∀ j, stressAction C κ a g j r = C.measuredStress (fzStress F κ) a g j r := by
  have hs : apart (hookShell r) (tsupport g) :=
    fun x hx y hy => hookShell_apart h x hx y (hk hy)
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

def defect (C : MultipletChart Z F) (κ : ℝ) (a : ι) (j : HookIdx)
    (x : Momentum) (n : ℕ) : H :=
  ((stressAction C κ a (localSample x n) j n - momentumAction (Z:=Z) a (localSample x n) j)
     Z.fields.vacuum : J.resolution.smooth)

theorem defect_eq (par : testParity C) (κ : ℝ) (a : ι) (j : HookIdx)
    {x : Momentum} {n : ℕ} (hn : clearance x < (n : ℝ)) :
    defect C κ a j x n = sample C (fzStress F κ) a j x n := by
  unfold defect sample columnError wallError
  rw [current_inside par κ a (localSample_compact x n) (cleared hn) (sample_support x n) hn j,
    map_sub]
  rfl

theorem defect_eventual (par : testParity C) (κ : ℝ) (a : ι) (j : HookIdx) (x : Momentum) :
    defect C κ a j x =ᶠ[atTop] sample C (fzStress F κ) a j x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (clearance x))] with n hn
  exact defect_eq par κ a j hn

#print axioms XuGap.VacuumStress.current_inside
#print axioms XuGap.VacuumStress.defect
#print axioms XuGap.VacuumStress.defect_eq
#print axioms XuGap.VacuumStress.defect_eventual

end XuGap.VacuumStress
