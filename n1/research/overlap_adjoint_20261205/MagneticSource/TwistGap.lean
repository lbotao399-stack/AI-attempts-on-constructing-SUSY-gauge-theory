import TwistWord

/-!
# Removing the simulated word from the flat comparison
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix Module Submodule
variable {U : Config n} {D B C W r : ℝ} {d : Band U B}
variable {m : ℕ} {Z : Reading d m}

def flatPrice := 1+freeCost

theorem flatPrice_pos : 0 < flatPrice := add_pos_of_pos_of_nonneg zero_lt_one freeCost_nonneg

def flatLate (B C : ℝ) (n : ℕ) :=
  8 ≤ n ∧ 0 ≤ B ∧ 0 ≤ C ∧ flatPrice * (2*B+C+1) ≤ n

theorem flat_absorb (a : flatLate B C n) :
    (n:ℝ)*flatPrice*((2*B+C+1)*(n:ℝ)⁻¹^2) ≤ 1 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  calc
    _ = flatPrice * (2*B+C+1)/n := by field_simp; ring
    _ ≤ _ := (div_le_one p).mpr a.2.2.2

theorem flat_gap (a : flatLate B C n) (t : pathPrice C)
    (q : U ∈ patch 1 ((n:ℝ)⁻¹^2)) (d : Band U B) (u : Fields n) :
    ‖u‖ ≤ n*flatPrice*‖bandDirac d.F u‖ := by
  have p := a.2.2.1
  have s := flatPrice_pos
  have b : 2*‖u‖ ≤ n*flatPrice*(‖bandDirac d.F u‖+2*B*(n:ℝ)⁻¹^2*‖u‖ + C*(n:ℝ)⁻¹^2*‖u‖) :=
    (lower_near t (by positivity) q d.width u).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Nat.cast_nonneg _)) (add_le_add (word_graph d u) le_rfl)
        (by positivity) (by positivity))
  have h := mul_le_mul_of_nonneg_right (flat_absorb a) (norm_nonneg u)
  linarith only [b,h,show 0 ≤ (n:ℝ)*flatPrice*(n:ℝ)⁻¹^2*‖u‖ by positivity]

theorem flat_point (a : flatLate B C n) (t : pathPrice C)
    (q : U ∈ patch 1 ((n:ℝ)⁻¹^2)) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (d : Band U B) (u : Fields n) (x : Site n) :
    ‖u x‖ ≤ (2*pointCost D)*‖bandDirac d.F u‖ := by
  have i := a.2.1
  have c := a.2.2.1
  refine (point_graph a.1 p h d u x).trans ?_
  rw [mul_comm 2 (pointCost D),mul_assoc (pointCost D) 2]
  apply mul_le_mul_of_nonneg_left _ (pointCost_pos p).le
  have w := mul_le_mul_of_nonneg_left (flat_gap a t q d u)
    (show 0 ≤ (2*B+1)*(n:ℝ)⁻¹^2 by positivity)
  have r := mul_le_mul_of_nonneg_right (flat_absorb a) (norm_nonneg (bandDirac d.F u))
  have s := flatPrice_pos
  linarith only [w,r,show 0 ≤ n*flatPrice*C*(n:ℝ)⁻¹^2*‖bandDirac d.F u‖ by positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flatPrice_pos
#print axioms XuGap.MagneticGrid.flat_absorb
#print axioms XuGap.MagneticGrid.flat_gap
#print axioms XuGap.MagneticGrid.flat_point
