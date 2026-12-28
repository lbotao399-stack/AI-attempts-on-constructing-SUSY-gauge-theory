import SeamFourier
import DiscreteBound

/-!
# Charged estimate in the ordinary seam coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar
variable {t d : ℕ} [NeZero r] [NeZero t]
variable (h : n=m*r) (g : n=d*t)

theorem slash_fourier (u : Layer n) :
    partialFourier (discreteSlash (boxSteps h g) u) = discreteSlash (turnedSteps h g) (partialFourier u) := by
  rw [discreteSlash,discreteSlash,map_sum]
  apply sum_congr rfl
  intro i _
  rw [partial_spin,meanDelta,meanDelta,map_smul,map_sub,forward_fourier,backward_fourier]

theorem lap_fourier (i : Fin 4) (u : Layer n) :
    partialFourier (laplace (boxSteps h g i) u) = laplace (turnedSteps h g i) (partialFourier u) := by
  rw [laplace,laplace,map_add,map_sub,map_smul,forward_fourier,backward_fourier]

def testBox := (readOrbit (straight h) (reversed g)).comp partialFourier

omit [NeZero r] in
theorem box_card (h : n=m*r) : Fintype.card (Plane n) = n*r*m := by
  rw [show Fintype.card (Plane n) = n*n by simp [Plane,ZMod.card]]
  nth_rw 2 [h]
  ring

theorem box_rank (a : speed (n*r) ≤ 1/16) (b : speed (n*t) ≤ 1/16) :
    finrank ℂ (ChargedRead (straight h) (reversed g)) ≤ m*d :=
  charged_rank (straight h) (reversed g) a b (box_card h) (box_card g)

theorem discrete_box_bound (a : speed (n*r) ≤ 1/16) (b : speed (n*t) ≤ 1/16)
    (e : Even n) {s : ℝ} (hs : 0 ≤ s)
    (sp : s ≤ speed (n*r)) (sq : s ≤ speed (n*t))
    (u : Layer n) (test : testBox h g u = 0) :
    s*‖u‖^2 ≤ 2*‖discreteSlash (boxSteps h g) u‖^2 +
      5000*∑ i, ‖laplace (boxSteps h g i) u‖^2 := by
  have a' := discrete_charged_bound (straight h) (reversed g) a b
    (e.mul_right _) (e.mul_right _) hs sp sq (partialFourier u) test
  change s*‖partialFourier u‖^2 ≤ 2*‖discreteSlash (turnedSteps h g) (partialFourier u)‖^2 +
    5000*∑ i, ‖laplace (turnedSteps h g i) (partialFourier u)‖^2 at a'
  simp only [←slash_fourier,←lap_fourier,partial_norm,←Finset.mul_sum] at a'
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  apply (_root_.mul_le_mul_left (show (0:ℝ)<(n:ℝ)^2 by positivity)).mp
  linarith only [a']

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slash_fourier
#print axioms XuGap.MagneticGrid.lap_fourier
#print axioms XuGap.MagneticGrid.box_card
#print axioms XuGap.MagneticGrid.box_rank
#print axioms XuGap.MagneticGrid.discrete_box_bound
