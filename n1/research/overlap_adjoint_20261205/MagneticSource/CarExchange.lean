import CarWord

/-!
# One exact contraction at the missing modes, with annihilations left in their original order
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}

def contractLetter (T : BandSlope d) (u : Fields n) (z : Source n) :=
  if z.1 then ⟪u,birth d T z.2⟫_ℂ else 0

theorem exchange_letter (T : BandSlope d) (u : Fields n) (z : Source n) (f : State n) :
    eraseField u (finalLetter T z f) =
      contractLetter T u z • f - finalLetter T z (eraseField u f) := by
  rcases z with ⟨_|_,v⟩
  · change eraseField u (eraseField (removal d T v) f) = (0:ℂ) • f - _
    rw [zero_smul]
    exact eq_sub_of_add_eq (erase_car u _ f)
  · exact eq_sub_of_add_eq (field_car u (birth d T v) f)

def smallLetter (d : Band U B) (D : ℝ) := zeroCost D B d.A*(n:ℝ)⁻¹^2

def wholeLetter (d : Band U B) (D : ℝ) (s : Selection) := letterCost d.A (complementCost D s)

def costs (T : BandSlope d) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧
  (∀ z f, ‖finalLetter T z f‖ ≤ b*slotSum z.2*‖f‖) ∧
  ∀ u ∈ missing d.F, ‖u‖ = 1 → ∀ z, ‖contractLetter T u z‖ ≤ a*slotSum z.2

theorem actual_costs (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (d : Band U B) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (T : BandSlope d) : costs T (smallLetter d D) (wholeLetter d D s) := by
  have a : 0 ≤ smallLetter d D := mul_nonneg (zeroCost_pos p d).le (sq_nonneg _)
  refine ⟨a,zero_le_one.trans (letterCost_one d.ha (complementCost_pos p s).le),?_,?_⟩
  · rintro ⟨_|_,v⟩ f
    · exact (erase_norm _ _).trans
        (mul_le_mul_of_nonneg_right (removal_norm p h g d q T v) (norm_nonneg _))
    · exact (insert_norm _ _).trans
        (mul_le_mul_of_nonneg_right (birth_norm p h g d q T v) (norm_nonneg _))
  · rintro u hu eu ⟨_|_,v⟩
    · exact (show ‖(0:ℂ)‖ = 0 from norm_zero).trans_le (mul_nonneg a (slotSum_nonneg v))
    · have e := birth_small p h g d T v u hu
      rw [eu,mul_one] at e
      exact e

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.exchange_letter
#print axioms XuGap.MagneticGrid.actual_costs
