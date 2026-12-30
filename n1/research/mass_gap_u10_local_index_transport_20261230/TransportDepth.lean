import XuGap.TransportLevel

/-! The level count disappears from a geometric upper bound. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {Ω : Type*}


theorem finite_sum_bound {r : ℝ} (hr : 0 ≤ r) (h₁ : r < 1) (t : ℕ) :
    (∑ i ∈ Finset.range t, r^i) ≤ 1 / (1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  have e := geom_sum_mul r t
  linarith only [e, pow_nonneg hr t]

theorem total_debit {L : ℕ → Level Ω} {t : ℕ} {p D r : ℝ}
    (hD : 0 ≤ D) (hr : 0 ≤ r) (h₁ : r < 1)
    (hb : ∀ j ∈ Finset.range t, debit (L j) ≤ D * r^j)
    (hs : D ≤ (1-p)*(1-r)) :
    p ≤ 1 - ∑ j ∈ Finset.range t, debit (L j) := by
  have u : D * (1/(1-r)) ≤ 1-p := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith : 0 < 1-r)]
    exact hs
  have he := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at he
  have hl := he.trans ((mul_le_mul_of_nonneg_left (finite_sum_bound hr h₁ t) hD).trans u)
  exact le_sub_comm.mpr hl

theorem exponential_count {a e f b : ℝ} {l : Level Ω}
    (ha : 0 ≤ a) (he : (l.count:ℝ) ≤ a * Real.exp e)
    (hp : e + f ≤ l.penalty) (hb : a * Real.exp (-f) ≤ b) :
    debit l ≤ b := by
  unfold debit
  calc
    _ ≤ (a*Real.exp e) * Real.exp (-l.penalty) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ a * Real.exp (-f) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha
    _ ≤ _ := hb

theorem mesh_debit {D k τ x δ : ℝ} {l : Level Ω} {j : ℕ}
    (hD : 0 ≤ D) (he : (l.count:ℝ) ≤ D * Real.exp (4*x))
    (hp : (4+τ)*x ≤ l.penalty) (ht : 0 ≤ τ)
    (hx : k + (j:ℝ)*δ ≤ x) :
    debit l ≤ (D * Real.exp (-(τ*k))) * Real.exp (-(τ*δ))^j := by
  refine exponential_count (f := τ*x) hD he (by linarith only [hp]) ?_
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hx ht])) hD

#print axioms XuGap.LocalIndex.finite_sum_bound
#print axioms XuGap.LocalIndex.total_debit
#print axioms XuGap.LocalIndex.exponential_count
#print axioms XuGap.LocalIndex.mesh_debit

end XuGap.LocalIndex
end
