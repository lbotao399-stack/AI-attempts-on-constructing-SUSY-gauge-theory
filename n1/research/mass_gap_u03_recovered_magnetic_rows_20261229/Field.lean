import Recovered.Word
import Recovered.Quadratic
import TwistRows

/-! A common bound for the true magnetic patch and any flat vacuum chord radius. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open scoped Matrix.L2OpNorm

def small (A : Config n) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ z : LoopSlot n, z.long = false → ‖z.read A‖ ≤ u

theorem magnetic_small (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    small A (markPrice s * (n:ℝ)⁻¹^2) :=
  ⟨mul_nonneg (mark_pos _).le (sq_nonneg _),fun z h =>
    (loop_small q z h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

theorem vacuum_small (hr : 0 ≤ r) (q : A ∈ patch 1 r) : small A (4*r) := by
  refine ⟨by positivity,?_⟩
  intro z h
  cases z with
  | winding => cases h
  | localSquare x p i j ne k =>
    rw [LoopSlot.read,Complex.norm_real,Real.norm_eq_abs]
    apply (based_chord _ _ _).trans
    have a : unitaryLink 1 = 1 := Units.ext rfl
    have b : coverSquare (1:Config n) (endSite p x) i j = 1 := by simp [coverSquare,a]
    have f := cover_step A 1 _ q (endSite p x) i j
    rw [b] at f
    exact f

theorem small.raise (h : small A u) (g : u ≤ t) : small A t :=
  ⟨h.1.trans g,fun z e => (h.2 z e).trans g⟩

#print axioms XuGap.MagneticGrid.Recovered.small
#print axioms XuGap.MagneticGrid.Recovered.magnetic_small
#print axioms XuGap.MagneticGrid.Recovered.vacuum_small
#print axioms XuGap.MagneticGrid.Recovered.small.raise

end XuGap.MagneticGrid.Recovered
end
