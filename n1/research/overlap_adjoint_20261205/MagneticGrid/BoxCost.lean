import OrbitPrice
import FlatWindows

/-!
# Quantitative commutator costs for both charges and the neutral word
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

theorem partial_size (u : Layer n) : ‖partialFourier u‖ = (n:ℝ)*‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,partial_norm]

theorem raw_plaquettes (hm : m ≤ 2) (hd : d ≤ 2) :
    plaquetteCost (boxSteps h g) (16*(n:ℝ)⁻¹^2) := by
  have a : plaquetteCost (turnedSteps h g) (16*(n:ℝ)⁻¹^2) :=
    orbit_price (straight h) (reversed g) (by positivity)
      (flux_chord_bound h hm) (flux_chord_bound g hd)
  intro i j v
  have e := a i j (partialFourier v)
  rw [←forward_fourier,←forward_fourier,←forward_fourier,←forward_fourier,
    ←map_sub,partial_size,partial_size,mul_left_comm] at e
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  exact (_root_.mul_le_mul_left hn).mp e

theorem charged_plaquettes (hm : m ≤ 2) (hd : d ≤ 2) (b : Bool) :
    plaquetteCost (oriented b (boxSteps h g)) (16*(n:ℝ)⁻¹^2) := by
  have a := raw_plaquettes h g hm hd
  cases b
  · exact a
  · intro i j
    exact cross_turn (U:=boxSteps h g i) (V:=boxSteps h g j) (a i j) (reverseAxis i) (reverseAxis j)

theorem charged_spin (b : Bool) : spinFree (oriented b (boxSteps h g)) := by
  cases b
  · exact box_spin h g
  · exact reverse_spin (box_spin h g)

theorem flat_plaquettes (n : ℕ) [NeZero n] : plaquetteCost (flatSteps n) 0 := by
  intro i j
  apply cross_trivial _ _ le_rfl
  intro v
  apply PiLp.ext
  intro x
  rw [flat_apply,flat_apply,flat_apply,flat_apply,add_right_comm]

theorem flat_bounds (k : ℕ) :
    DifferenceBounds (flatSteps n) (fullWord (flatSteps n) k) gradientCost (n:ℝ)⁻¹ := by
  refine ⟨gradient_positive.le,?_,?_⟩
  · intro i v
    refine (free_gradient k i v).trans (mul_le_mul ?_
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _) gradient_positive.le)
    have m := moment_nonneg
    have f := freeCost_nonneg
    unfold gradientCost
    nlinarith
  · intro i v
    have e := commute_word (flat_spin n) (flat_plaquettes n) le_rfl k i v
    rw [zero_mul,zero_mul] at e
    exact e.trans (by have := gradient_positive; positivity)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.partial_size
#print axioms XuGap.MagneticGrid.raw_plaquettes
#print axioms XuGap.MagneticGrid.charged_plaquettes
#print axioms XuGap.MagneticGrid.charged_spin
#print axioms XuGap.MagneticGrid.flat_plaquettes
#print axioms XuGap.MagneticGrid.flat_bounds
