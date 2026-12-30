import YM.CF.BProof.Dream.Firth
import YM.CF.BProof.Dream.North
import YM.CF.BProof.Centers
/-! The center acts trivially on the adjoint, so moving the reference pairing by a center
element does nothing and its winding is zero. -/
--@upstream 5 10

def living : Op Sheet := shiftB 1
def colour (Z : E) : Op Sheet := each (fund Z) * living * (each (fund Z))ᵀ
lemma living_star : star living = living := shiftB_star 1
lemma each_center (i : Fin 2) : each (fund (center i)⁻¹) = 1 := by
 have h : fund (center i) = 1 ∨ fund (center i) = -1 := by
  have e : eta = -1 := by unfold eta; rw [show (2 * (Real.pi:ℂ) * Complex.I / ((2:ℕ):ℂ)) = Real.pi * Complex.I by push_cast; ring]; exact Complex.exp_pi_mul_I
  rw [fund, mat_center, e]; fin_cases i
  · left; rw [show (((⟨0, by decide⟩ : Fin 2)).val) = 0 from rfl, pow_zero, one_smul]; rfl
  · right; rw [show (((⟨1, by decide⟩ : Fin 2)).val) = 1 from rfl, pow_one, neg_smul, one_smul]; rfl
 rw [fund_inv]; rcases h with h | h <;> rw [h]
 · rw [star_one, each_one]
 · rw [star_neg, star_one]; ext a b; fin_cases a <;> fin_cases b <;> simp [each]
/-- For the adjoint every center element fixes the reference pairing. -/
lemma colour_center (i : Fin 2) : colour (center i)⁻¹ = living := by
 rw [colour, each_center, transpose_one, one_mul, mul_one]
lemma centreS (i : Fin 2) : Whirl (colour (center i)⁻¹ * star living) 0 := by
 rw [colour_center, show living * star living = 1 from (shiftB_U 1).2]; exact whirl_one
end YM.CF.BProof.Dream
