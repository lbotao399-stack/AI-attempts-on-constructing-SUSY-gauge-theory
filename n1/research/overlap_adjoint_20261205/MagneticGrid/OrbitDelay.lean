import BuildWindows
import WordFloor

/-!
# Uniform kernel bounds for both charged signs and the neutral field
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 360000
set_option maxRecDepth 4000

open Module
open XuGap.MagneticSpin947 (Spin)
variable {n t : ℕ} [NeZero n] [NeZero t]
variable (h : n=1*n) (g : n=2*t)

def orbitDelay : ℝ := max (7000*gradientCost^2) (112*gradientCost^2*secondMoment)

theorem orbit_after (a : orbitDelay ≤ n) :
    7*gradientCost^2*(n:ℝ)⁻¹ ≤ 1/1000 ∧
    7*gradientCost^2*(n:ℝ)⁻¹*secondMoment ≤ 1/16 := by
  have p : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨l,r⟩ := max_le_iff.mp a
  rw [mul_right_comm _ _ secondMoment,←div_eq_mul_inv,←div_eq_mul_inv,
    div_le_div_iff₀ p (by norm_num),div_le_div_iff₀ p (by norm_num)]
  constructor <;> linarith

theorem inverse_side (n : ℕ) [NeZero n] : 0 < (n:ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))

def filterWord {α : Type} [Fintype α] (T : Directions (Section α)) (k : ℕ) (n : ℕ) [NeZero n] :=
  regularize (inverse_side n) (fullWord T k)

def chargedTest (b : Bool) (k : ℕ) :=
  (testCharge h g b).comp (filterWord (oriented b (boxSteps h g)) k n)

def neutralTest (n : ℕ) [NeZero n] (k : ℕ) :=
  (mode (0:FlatSite n)).comp (filterWord (flatSteps n) k n)

theorem charged_floor (a : 32 ≤ n) (l : orbitDelay ≤ n) (b : Bool) (k : ℕ) (u : Layer n)
    (z : chargedTest h g b k u = 0) :
    (n:ℝ)⁻¹/2*‖u‖ ≤ ‖fullWord (oriented b (boxSteps h g)) k u‖ := by
  have e : Even n := ⟨t, by omega⟩
  let T := oriented b (boxSteps h g)
  let v := filterWord T k n u
  have w : testCharge h g b v = 0 := z
  have r := charge_result h g a e rfl rfl b v w
  exact regular_floor (T:=T) (k:=k) (u:=u) (inverse_side n)
    (charged_bounds h g (by decide) (by decide) b k) (orbit_after l).1 (orbit_after l).2 r

theorem neutral_floor (l : orbitDelay ≤ n) (k : ℕ) (u : FlatGrid n)
    (z : neutralTest n k u = 0) :
    (n:ℝ)⁻¹/2*‖u‖ ≤ ‖fullWord (flatSteps n) k u‖ :=
  regular_floor (T:=flatSteps n) (k:=k) (u:=u) (inverse_side n) (flat_bounds k)
    (orbit_after l).1 (orbit_after l).2 (flat_result (filterWord (flatSteps n) k n u) z)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.orbit_after
#print axioms XuGap.MagneticGrid.inverse_side
#print axioms XuGap.MagneticGrid.charged_floor
#print axioms XuGap.MagneticGrid.neutral_floor
