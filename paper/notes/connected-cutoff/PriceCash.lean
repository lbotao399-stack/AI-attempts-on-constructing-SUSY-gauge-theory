import PricePackets
import PriceCount

/-! # Paying for the incident faces out of the compulsory packet estimate

Increase the exponent paid on each inventory site by 24 M and keep
the remaining compulsory suppression. The original packet hit test then
applies with its unchanged cover exponent and budget. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start YM.WilsonStartup.Padded
open scoped Classical

theorem price_cash_shift (n : Side) (a : BudgetPoint) (σ z : ℝ) (i : ℕ) :
    cash n a (σ+z) i * Real.exp (z * (inventory n i).card) = cash n a σ i := by
  unfold cash offer inventory
  split_ifs <;> try exact zero_mul _
  rw [← Real.exp_add]
  congr 1
  ring

variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint} {r : ℝ → ℝ}
    {l σ κ γ b M : ℝ}

theorem pricePackets_money (f : ℝ → ℝ) (hD : Decent D a) (hM : 0 ≤ M)
    (hr : ∀ g : G.El, |r (G.chord g ^ 2)| ≤ Real.exp M)
    (h : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b) (i : ℕ) (U : Config G n) :
    ‖(pricePackets G n f r D a b).K i U‖ ≤ Real.exp (-(κ-24*M)) * cash n a σ i := by
  have hm : ‖(raw G n D a b).K i U‖ ≤
      Real.exp (-(κ-24*M)) * cash n a (σ+24*M) i := by
    rw [Real.norm_eq_abs]
    exact forced_money (κ:=κ-24*M) (σ:=σ+24*M) hD (sub_nonneg.mpr hc) h.slope
      (by linarith only [h.allows]) hb i U
  change ‖(raw G n D a b).K i U * priceAttach r (inventory n i) U‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul hm (priceAttach_bound hM hr (inventory n i) U)
    (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (cash_pos _))).trans_eq ?_
  rw [mul_assoc,price_cash_shift]

theorem pricePackets_bound (f : ℝ → ℝ) (hD : Decent D a) (hM : 0 ≤ M)
    (hr : ∀ g : G.El, |r (G.chord g ^ 2)| ≤ Real.exp M)
    (h : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b) :
    (pricePackets G n f r D a b).KBound a (Real.exp γ - 1) := by
  refine ⟨cash n a σ,fun i => ⟨cash_pos _,fun U => ?_⟩,fun x => ?_⟩
  · exact (pricePackets_money f hD hM hr h hc hb i U).trans
      (mul_le_of_le_one_left (cash_pos _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hc))))
  let cost := fun i => if x ∈ extent n i then a.mass (extent n i) (cash n a σ i) else 0
  have hn (i : ℕ) : 0 ≤ cost i := by
    unfold cost BudgetPoint.mass
    split
    · exact mul_nonneg (Real.exp_pos _).le (cash_pos _)
    · exact le_rfl
  have hh := h.packets.hit (n:=n) x
  have he (i : ℕ) : cost i ≤ (if x ∈ extent n i then
      cash n a σ i * Real.exp ((a.supportExponent+1)*coverNumber a.B (extent n i)) else 0) := by
    unfold cost
    split
    · rw [BudgetPoint.mass,mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
        (cash_pos _)
    · exact le_rfl
  have hs := hh.2.1.of_nonneg_of_le hn he
  exact ⟨hn,hs,(hs.tsum_le_tsum he hh.2.1).trans hh.2.2⟩

end Paper.Occupied
end
