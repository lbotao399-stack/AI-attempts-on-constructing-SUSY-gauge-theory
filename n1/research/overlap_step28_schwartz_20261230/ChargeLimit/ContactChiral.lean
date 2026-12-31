import ChargeLimit.ContactGroup
import Paper.Invariance

/-! The chiral change of variables on literal, possibly coincident
polynomials. It is triangular and has order four. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Complex

lemma quarter_product (p : Component N) : quarter p * quarter p = -1 := by
  by_cases h : p.2.1.val < 2 <;> simp [quarter,chirality,h]

lemma covariance_sign (p r : Component N) :
    quarter p * C N p r * quarter r = -C N p r := by
  by_cases h : quarter r = quarter p
  · rw [h,mul_comm (quarter p),mul_assoc,quarter_product,mul_neg_one]
  suffices C N p r = 0 by simp [this]
  obtain ⟨x,α,a⟩ := p
  obtain ⟨y,β,b⟩ := r
  fin_cases α <;> fin_cases β <;> simp_all [C,onSpin,chargeConj,quarter,chirality]

abbrev turn (N : ℕ+) : Grassmann N →ₐ[ℂ] Grassmann N := frame quarter

theorem turn_twice (A : Grassmann N) :
    turn N (turn N A) = Finite.flip N A := by
  unfold turn frame
  rw [subst_comp,diagonal_mul_diagonal]
  simp only [quarter_product]
  rw [show (diagonal (fun _ : Component N => (-1:ℂ))) = -1 by
    rw [← diagonal_one,diagonal_neg]]
  rfl

theorem turn_wick (t : ℂ) (A : Grassmann N) :
    turn N (wick N t A) = wick N (-t) (turn N A) := by
  have hi (p : Component N) : quarter p * (-quarter p) = 1 := by
    rw [mul_neg,quarter_product,neg_neg]
  have hc (p r : Component N) :
      quarter p * ((-t) * C N p r * quarter r) = t * C N p r := by
    rw [show quarter p * ((-t) * C N p r * quarter r) =
      -t * (quarter p * C N p r * quarter r) by ring,covariance_sign]
    ring
  have he := ((rule N (-t)).change (g:=fun p => -quarter p) hi hc).unique (rule N t)
  have e : frame (fun p => -quarter p) (wick N (-t) (turn N A)) = wick N t A :=
    LinearMap.congr_fun he A
  rw [← e]
  exact frame_cancel (fun r => (mul_comm _ _).trans (hi r)) _

/-- Conjugation by the actual contact transform on observables. -/
def rotateLiteral (N : ℕ+) : Map N :=
  (wick N 1).comp ((turn N).toLinearMap.comp (wick N (-1)))

theorem rotate_apply (A : Grassmann N) :
    rotateLiteral N A = wick N 2 (turn N A) := by
  change wick N 1 (turn N (wick N (-1) A)) = _
  rw [turn_wick,neg_neg,wick_add,one_add_one_eq_two]

theorem rotate_average (A : Grassmann N) :
    rotateLiteral N (average N A) = average N (turn N A) := by
  rw [← wick_one]
  change wick N 1 (turn N (wick N (-1) (wick N 1 A))) = _
  rw [wick_left]

theorem rotate_twice (A : Grassmann N) :
    rotateLiteral N (rotateLiteral N A) = Finite.flip N A := by
  rw [rotate_apply,rotate_apply,turn_wick,wick_right,turn_twice]

theorem rotate_four (A : Grassmann N) :
    rotateLiteral N (rotateLiteral N (rotateLiteral N (rotateLiteral N A))) = A := by
  rw [rotate_twice,rotate_twice,flip_twice]

end ChargeLimit.Contact
