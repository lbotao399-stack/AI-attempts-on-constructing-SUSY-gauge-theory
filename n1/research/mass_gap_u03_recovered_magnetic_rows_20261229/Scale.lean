import Recovered.Table

/-! The existing magnetic and vacuum scales can be chosen before the width, depth or primitive data. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}

structure Scale (p : PatchChoice) (S : MagneticScales) (d : Caps) (a r J D e W : ℝ) : Prop where
  pair : Chosen p S (budgetPrice d) 1 r J D e
  empty : VacuumTime S (budgetPrice d) 1 r W
  late : doubleWindow S.n a
  pos : 0 < S.x

theorem scale_late (p : PatchChoice) (d : Caps) (B J : ℝ) (ha : 0 < a)
    (hr : 0 < r) (hD : 0 ≤ D) (hW : 0 ≤ W)
    {f : ℝ → ℝ} (pe : ∀ᶠ x in atTop, 0 ≤ f x) (he : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
      ∀ S : MagneticScales, S.x = x → S.n = 32*3^i*3^(periodIndex x i) → S.c ≤ p.c →
        Scale p S d a r J D (f x) W := by
  have h := (budget_pos d).le
  have t := chosen_eventually p _ 1 _ J _ B h hr hD pe he
  have v := vacuum_eventually _ 1 _ _ B h hr hW
  filter_upwards [t,v,period_delay B 0,
    target_tendsto.eventually (eventually_ge_atTop (16/a^2)),eventually_gt_atTop 0]
    with x y z g l c
  intro i b S sx side hc
  refine ⟨y i b S sx side hc,z i b S sx side,?_,by rwa [sx]⟩
  have u := l.trans (terminal_side (g i b)).1
  rw [← side,div_le_iff₀ (by positivity),mul_comm] at u
  exact double_late ha u

#print axioms XuGap.MagneticGrid.Recovered.Scale
#print axioms XuGap.MagneticGrid.Recovered.scale_late

end XuGap.MagneticGrid.Recovered
end
