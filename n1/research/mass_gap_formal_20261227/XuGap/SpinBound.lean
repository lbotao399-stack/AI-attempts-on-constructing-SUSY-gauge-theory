import XuGap.SpinCharge

/-!
# Costs of real charges on an energy band and a smoothed input
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Real
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (S : Superalgebra D) (z : ℂ)

def spinCost (z : ℂ) : ℝ := 4 * (1+‖z‖)

theorem spinCost_nonneg (z : ℂ) : 0 ≤ spinCost z := by unfold spinCost; positivity

theorem Superalgebra.spin_bound (x : D) {M : ℝ}
    (h : ∀ i, ‖S.Q i x‖ ≤ 2*M ∧ ‖S.bar i x‖ ≤ 2*M) :
    ‖S.spin z x‖ ≤ spinCost z * M := by
  have b (A B : D) (c : ℂ) (hc : ‖c‖ = ‖z‖)
      (ha : ‖A‖ ≤ 2*M) (hb : ‖B‖ ≤ 2*M) :
      ‖A + c • B‖ ≤ 2*M + ‖z‖ * (2*M) := by
    refine (norm_add_le _ _).trans (add_le_add ha ?_)
    rw [norm_smul,hc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have e := b _ _ z rfl (h 0).1 (h 1).1
  have f := b _ _ (conj z) (RCLike.norm_conj z) (h 0).2 (h 1).2
  rw [Superalgebra.spin,LinearMap.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add e f).trans_eq (by unfold spinCost; ring))

theorem Superalgebra.spin_order : OrderOne S.shiftEnergy (S.spin z) := by
  refine ⟨spinCost z * 2,mul_nonneg (spinCost_nonneg z) (by norm_num),fun x => ?_⟩
  rw [mul_assoc]
  refine S.spin_bound z x (fun i => ?_)
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  exact S.charge_order i x

variable {E r K : ℝ} {A : Module.End ℂ D}

theorem Superalgebra.spin_estimate (v x : D) (hx : ‖x‖ ≤ ‖v‖)
    (he : 0 ≤ E) (hb : ‖S.P 0 x‖ ≤ E * ‖v‖) :
    ‖S.spin z x‖ ≤ spinCost z * √E * ‖v‖ := by
  rw [mul_assoc]
  refine S.spin_bound z x ?_
  intro i
  have h := S.component x i
  have h₁ := (Complex.re_le_norm ⟪x,S.P 0 x⟫_ℂ).trans (norm_inner_le_norm x _)
  have h₂ := h₁.trans (mul_le_mul hx hb (norm_nonneg _) (norm_nonneg _))
  have h₃ : (2 * (√E * ‖v‖))^2 = 4 * (‖v‖ * (E * ‖v‖)) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt he]
    ring
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [h₃] <;>
    nlinarith [sq_nonneg ‖S.Q i x‖,sq_nonneg ‖S.bar i x‖]

theorem Superalgebra.scaled_spin (v x : D) (hx : ‖x‖ ≤ ‖v‖)
    (hr : 0 < r) (hk : 0 ≤ K) (hb : r * ‖S.P 0 x‖ ≤ K * ‖v‖) :
    √r * ‖S.spin z x‖ ≤ spinCost z * √K * ‖v‖ := by
  have h : ‖S.P 0 x‖ ≤ K/r * ‖v‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hr]
    exact hb
  refine (mul_le_mul_of_nonneg_left (S.spin_estimate z v x hx (div_nonneg hk hr.le) h)
    (sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc,mul_left_comm,← Real.sqrt_mul hr.le,mul_div_cancel₀ K hr.ne']

def variationCost (z : ℂ) (K : ℝ) : ℝ := spinCost z * (√(K+1)+1)

theorem variationCost_nonneg (z : ℂ) (K : ℝ) : 0 ≤ variationCost z K :=
  mul_nonneg (spinCost_nonneg z) (by positivity)

theorem Superalgebra.smooth_cost (hr : 0 < r) (hk : 0 ≤ K)
    (ha : ∀ x, ‖A x‖ ≤ ‖x‖) (hb : ∀ x, r * ‖oddDiff (S.P 0) A x‖ ≤ K * ‖x‖)
    (x : D) (hx : r * ‖S.P 0 x‖ ≤ ‖x‖) :
    √r * ‖oddDiff (S.spin z) A x‖ ≤ variationCost z K * ‖x‖ := by
  have he : r * ‖S.P 0 (A x)‖ ≤ (K+1) * ‖x‖ := by
    have h := norm_add_le (S.P 0 (A x) - A (S.P 0 x)) (A (S.P 0 x))
    rw [sub_add_cancel] at h
    have e := mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (ha _))) hr.le
    rw [mul_add] at e
    have k := hb x
    rw [oddDiff_apply] at k
    linarith
  have h₁ := S.scaled_spin z x (A x) (ha _) hr (by positivity) he
  have h₂ := S.scaled_spin z x x le_rfl hr zero_le_one (by rw [one_mul]; exact hx)
  rw [Real.sqrt_one,mul_one] at h₂
  rw [oddDiff_apply]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl (ha _))) (sqrt_nonneg r)).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by unfold variationCost; ring)

#print axioms XuGap.spinCost_nonneg
#print axioms XuGap.Superalgebra.spin_bound
#print axioms XuGap.Superalgebra.spin_order
#print axioms XuGap.Superalgebra.spin_estimate
#print axioms XuGap.Superalgebra.scaled_spin
#print axioms XuGap.variationCost_nonneg
#print axioms XuGap.Superalgebra.smooth_cost

end XuGap
