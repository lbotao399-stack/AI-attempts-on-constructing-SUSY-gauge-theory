import ConnectedGas.Tilt

/-! The connected tail has no extra geometric denominator. A site bound R and spare cardinal exponent a suffice whenever R is at most r times exp(a)-1. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [Fintype I]

variable {a R : ℝ} (ha : 0 ≤ a)
    (priceAt : ∀ s, (∑ i, if s ∈ A i then p i * Real.exp (a * (A i).card) else 0) ≤ R)
    (small : 1+R ≤ Real.exp a)

include hp ha priceAt in
theorem finite_tail {r : ℝ} (hr : 0 ≤ r) (u : r ≤ 1) (cap : R ≤ r*(Real.exp a - 1))
    (d : ℕ) (D : Finset ℕ) (lo : ∀ n ∈ D, d ≤ n) :
    ∑ n ∈ D, level A {s} p (n+1) ≤ R * r^d := by
  let N := D.sup id + 1
  have sub : D ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  rcases hr.eq_or_lt with he | pos
  · subst r
    have nonpos : R ≤ 0 := by simpa only [zero_mul] using cap
    have zero : R = 0 := nonpos.antisymm ((Finset.sum_nonneg (fun i _ => by
      split
      · exact mul_nonneg (hp i) (Real.exp_pos _).le
      · exact le_rfl)).trans (priceAt s))
    subst R
    rw [zero_mul]
    exact (term_sum_mono A {s} p hp D N sub).trans (point A s p hp ha priceAt
      (by rw [add_zero]; exact Real.one_le_exp_iff.mpr ha) N)
  · have pc := scaled_site A p priceAt r⁻¹ (inv_nonneg.mpr pos.le)
    have cut : 1 + r⁻¹*R ≤ Real.exp a := by
      have h := (inv_mul_le_iff₀ pos).mpr cap
      linarith
    have b := tilted A s (fun i => r⁻¹ * p i)
      (fun i => mul_nonneg (inv_nonneg.mpr pos.le) (hp i)) ha pc cut r pos.le u D sub lo
    have eq : (fun i => r*(r⁻¹*p i)) = p := funext fun i => mul_inv_cancel_left₀ pos.ne' _
    rw [eq,pow_succ,mul_assoc,mul_inv_cancel_left₀ pos.ne',mul_comm (r^d)] at b
    exact b

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.finite_tail
