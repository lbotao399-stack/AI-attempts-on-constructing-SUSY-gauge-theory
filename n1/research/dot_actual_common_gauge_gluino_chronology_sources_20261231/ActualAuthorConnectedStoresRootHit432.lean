import YM.Push.ABSOLUTE_SUMS.Delay

/-! Small actual author Stores root-price producer at the exact Delayed
monitor (before importing the substantially larger Esti.Hos stack).
Connected **typed Stores**, not sites or arbitrary coefficient variants,
are counted; zero seed records do not enter. The existing Esti.Rix.hatV
identifies this monitor with scaleM on the author's physical stage. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Esti
open YM Lattice Wilson RG Pressure Filter
open Push.AbsoluteSums Push.AbsoluteSums.Packets
open Push.AbsoluteSums.Delay
open scoped Topology BigOperators Classical

theorem actualAuthorConnectedStoresRootHit432
    (G : Gauge) (L : Side) (d a : ℝ) (hd : 0 < d) (ha : 0 ≤ a) (l : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {c f : Side} (S : StepData c f), S.patch.L = L →
        Ac.Hit (fun A : Stores S => A.dome (l*radiusB x)) (radiusB x)
          (fun A => if connected S l (radiusB x) A then
            Real.exp (-hatWin G L d 1 x * (A.shares:ℝ)) else 0)
          a (Real.exp (-hatWin G L d 1 x/4)) := by
  filter_upwards [Delay.fits G L l hd zero_lt_one ha
    (show (0:ℝ) ≤ 0 by norm_num) 0 (show (0:ℝ)<2 by norm_num)]
    with x hx c f S hL
  subst L
  let W := hatWin G S.patch.L d 1 x
  let q := retained G S.patch.L d 1 x
  obtain ⟨hfit,hcharge⟩ := hx 0 W 1 (by simp) (le_refl _) zero_le_one (by simp)
  let w : Stores S → ℝ := fun A => Real.exp (-W * (A.shares:ℝ))
  have hhit := packet_hit S l (radiusB x) w (C:=1) (a:=a)
    (spend:=0) (gain:=W) (q:=q) zero_le_one hfit
    (fun A _ => ⟨(Real.exp_pos _).le,by simp [w,income]⟩)
  intro o
  exact budget_loosen (hhit o) (by simpa [q,W] using hcharge 0)

end YM.CF.Esti
