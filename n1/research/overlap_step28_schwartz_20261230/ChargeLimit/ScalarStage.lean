import ChargeLimit.ScalarBalance
import ChargeLimit.ScalarShift

/-! One extra multiplier acts linearly on both sides of the shifted
estimate. Sum over its monomials before using the product bound. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

structure Stage (p g : ℝ[X]) : Prop where
  pos : Positive g
  front : ∀ {x : ℝ}, 0 ≤ x → ∀ q : ℕ,
    low (g*p) x q ≤ g.eval x * low p x q
  edge : ∀ {x : ℝ}, 0 ≤ x → ∀ q : ℕ,
    low p x q * ((g*p).eval x - low (g*p) x q) ≤
      ((q:ℝ)+1) * p.eval x * band (g*p) x q

theorem Stage.add (u : Stage p g) (v : Stage p h) : Stage p (g+h) := by
  refine ⟨u.pos.add v.pos,fun {x} hx q => ?_,fun {x} hx q => ?_⟩
  · rw [add_mul,low_add,eval_add,add_mul]
    exact add_le_add (u.front hx q) (v.front hx q)
  rw [add_mul,low_add,eval_add,band_add,add_sub_add_comm,mul_add,mul_add]
  exact add_le_add (u.edge hx q) (v.edge hx q)

theorem Stage.monomial (hp : Balanced p) (ha : 0 ≤ z) (hj : j ≤ 2) :
    Stage p (C z * X^j) := by
  refine ⟨mono_pos ha _,fun {x} hx q => ?_,fun {x} hx q => ?_⟩
  · rw [low_shift,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_le_mul_of_nonneg_left (hp.pos.low_mono hx (Nat.sub_le q j)) (by positivity)
  rw [low_shift,band_shift,eval_mul,eval_mul,eval_C,eval_pow,eval_X,← mul_sub,
    mul_left_comm (low _ _ _),mul_left_comm (((q:ℝ)+1)*_)]
  exact mul_le_mul_of_nonneg_left (hp.shift hx hj q) (by positivity)

theorem Stage.close (u : Stage p g) (hp : Positive p) : Balanced (g*p) := by
  have hw := u.pos.mul hp
  refine ⟨hw,fun {x} hx q => ?_⟩
  refine (mul_le_mul_of_nonneg_right (u.front hx q)
    (sub_nonneg.mpr (hw.low_le hx q))).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (u.edge hx q) (u.pos.eval_nonneg hx)).trans ?_
  rw [eval_mul]
  exact le_of_eq (by ring)

end ChargeLimit.ScalarMass
