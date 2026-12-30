import SelectedSector.Pressure
import SelectedSector.Bumps

/-! Stability before solving the Ward problem. Only evenness and
ordinary spacelike locality of the original stress labels are needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open NativeSchwartz
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)
variable (T : Tags F Q bar)

include T in
theorem Current.local_wall (j : HookIdx) :
    F.densityLocal (F.hookOperator (J.source j)) := by
  intro i g hg f hf h
  rw [F.hook_compact _ _ hf]
  have e := F.localPair (J.source j) i _ _ (realSpaceTest_compact f hf) hg
    (fun x hx y hy => h x (realSpaceTest_support hf hx) y hy)
  rw [T.parity] at e
  exact e

include T in
theorem Current.stable {n m : ℕ} (j : HookIdx) (i : Bool × W)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (hn : tsupport f ⊆ localCone n) (hm : n ≤ m) :
    J.defect F j n i f = J.defect F j m i f := by
  have a : (1:ℝ) ≤ n+1 := by simp
  have b : (n:ℝ)+1 ≤ m+1 := by exact_mod_cast Nat.add_le_add_right hm 1
  have h := (J.local_wall T j).probe i f hf
  have d := h (fixedProfile ((n:ℝ)+1) - fixedProfile ((m:ℝ)+1))
    (by rw [sub_eq_add_neg]; exact (fixedProfile_compact a).add (fixedProfile_compact (a.trans b)).neg')
    (fun x hx y hy => stress_strip (by linarith : (n:ℝ) < n+1) x
      (fixedProfile_support a b hx) y (hn hy))
  rw [map_sub,sub_eq_zero] at d
  unfold Current.defect Current.difference Current.wall
  rw [map_sub,map_sub]
  exact congrArg (· - _) d

/-- One admissible integer radius per probe and component. -/
def Current.once (F : ContinuumFields S.resolution (Bool × W)) (j : HookIdx) (i : Bool × W)
    (f : SpaceTest) : Prop :=
  ∃ n : ℕ, tsupport f ⊆ localCone n ∧ J.defect F j n i f = 0

include T in
theorem Current.at_wall (j : HookIdx) (i : Bool × W)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (h : J.once F j i f) {n : ℕ} (hn : tsupport f ⊆ localCone n) :
    J.defect F j n i f = 0 := by
  obtain ⟨m,hm,e⟩ := h
  rcases le_total n m with h|h
  · exact (J.stable T j i f hf hn h).trans e
  · exact (J.stable T j i f hf hm h).symm.trans e

def center (x : Momentum) (k : ℕ) := probe x (shortBump zero_lt_one k)

theorem center_support {x : Momentum} {U : Set Momentum} (h : U ∈ 𝓝 x) :
    ∀ᶠ k in atTop, tsupport (center x k).val ⊆ U := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [(shortBump_limit zero_lt_one).eventually (gt_mem_nhds hr)] with k hk
  apply Subset.trans _ hb
  apply actualGroundTestShift_support_radius
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hs : y ∈ Function.support ((shortBump zero_lt_one k).normed volume) :=
    fun e => hy (show ((shortBump zero_lt_one k).normed volume y : ℂ) = 0 by
      rw [e,Complex.ofReal_zero])
  rw [ContDiffBump.support_normed_eq] at hs
  exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hs).trans hk).le

def interiorCone (n : ℕ) : Set Momentum :=
  {x | ‖timePart x‖ + ‖spatialPart x‖ < n}

theorem open_cone (n : ℕ) : IsOpen (interiorCone n) :=
  isOpen_lt (timePart.continuous.norm.add spatialPart.continuous.norm) continuous_const

theorem cone_inside {n : ℕ} : interiorCone n ⊆ localCone n := fun x h =>
  (show ‖timePart x‖ + ‖spatialPart x‖ < (n:ℝ) from h).le

theorem cover (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    ∀ᶠ n : ℕ in atTop, tsupport f ⊆ interiorCone n := by
  obtain ⟨r,hr⟩ := cone_of_compact hf
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r)] with n hn
  exact fun x hx => lt_of_le_of_lt (hr hx) hn

#print axioms XuGap.SelectedSector.Current.local_wall
#print axioms XuGap.SelectedSector.Current.stable
#print axioms XuGap.SelectedSector.Current.once
#print axioms XuGap.SelectedSector.Current.at_wall
#print axioms XuGap.SelectedSector.center
#print axioms XuGap.SelectedSector.center_support
#print axioms XuGap.SelectedSector.interiorCone
#print axioms XuGap.SelectedSector.open_cone
#print axioms XuGap.SelectedSector.cone_inside
#print axioms XuGap.SelectedSector.cover
end XuGap.SelectedSector
