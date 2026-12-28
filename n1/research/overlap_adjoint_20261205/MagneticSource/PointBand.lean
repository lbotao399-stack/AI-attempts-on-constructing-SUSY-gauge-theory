import LocalAbsorb
import NativeWitness

/-!
# Point estimates on the kernel and the full orthogonal complement of the terminal graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n K : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {s : Selection}

theorem word_graph (d : Band U B) (u : Fields n) :
    ‖word d.width (seam U) (asSite u)‖ ≤ ‖bandDirac d.F u‖ + 2*B*(n:ℝ)⁻¹^2*‖u‖ := by
  have e := norm_sub_le_norm_sub_add_norm_sub (bandDirac d.F u) (bandDirac d.H u)
    (word d.width (seam U) (asSite u))
  rw [band_sub] at e
  have t := e.trans (add_le_add ((band_graph d).2.2.2 u) (d.comparison u))
  have a := norm_sub_le (bandDirac d.F u) (bandDirac d.F u-word d.width (seam U) (asSite u))
  rw [sub_sub_cancel] at a
  linarith only [a,t]

theorem point_graph (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (d : Band U B) (u : Fields n) (x : Site n) :
    ‖u x‖ ≤ pointCost D*(‖bandDirac d.F u‖+(2*B+1)*(n:ℝ)⁻¹^2*‖u‖) := by
  refine (word_point hn p h d.width u x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pointCost_pos p).le
  linarith only [word_graph d u]

theorem point_missing (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (d : Band U B) (u : Fields n) (hu : u ∈ missing d.F) (x : Site n) :
    ‖u x‖ ≤ pointCost D*(2*B+1)*(n:ℝ)⁻¹^2*‖u‖ := by
  have a := point_graph hn p h d u x
  rw [kills_missing (band_graph d).1 u hu,norm_zero,zero_add,←mul_assoc,←mul_assoc] at a
  exact a

def complementCost (D : ℝ) (s : Selection) := pointCost D*(97+192/s.ε)

theorem complementCost_pos (p : 0 ≤ D) (s : Selection) : 0 < complementCost D s := by
  have a := pointCost_pos p
  have b := s.shift.1
  unfold complementCost
  positivity

theorem ready_price (g : ready s B n K) :
    (2*B+1)*(n:ℝ)⁻¹^2 ≤ (96+192/s.ε)*(s.ε/(192*n)) := by
  have a := s.shift.1
  have b := (div_le_iff₀ a).mp g.2.2.2.2.2.1
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  have z : 0 < (n:ℝ) := zero_lt_one.trans_le u
  calc
    _ ≤ ((n:ℝ)*s.ε/2+n)*(n:ℝ)⁻¹^2 := mul_le_mul_of_nonneg_right
      (by linarith only [b,u,s.hD,le_abs_self (2*B+s.D)]) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem point_complement (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (u : Fields n) (hu : u ∈ (missing d.F)ᗮ) (x : Site n) :
    ‖u x‖ ≤ complementCost D s*‖bandDirac d.F u‖ := by
  have a := s.shift.1
  have b := (dirac_estimates s g d q).2.1 u hu
  refine (point_graph hn p h d u x).trans ?_
  rw [complementCost,mul_assoc (pointCost D)]
  apply mul_le_mul_of_nonneg_left _ (pointCost_pos p).le
  linarith only [mul_le_mul_of_nonneg_right (ready_price g) (norm_nonneg u),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 96+192/s.ε)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.word_graph
#print axioms XuGap.MagneticGrid.point_graph
#print axioms XuGap.MagneticGrid.point_missing
#print axioms XuGap.MagneticGrid.complementCost_pos
#print axioms XuGap.MagneticGrid.ready_price
#print axioms XuGap.MagneticGrid.point_complement
