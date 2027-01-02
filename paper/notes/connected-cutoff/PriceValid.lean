import PriceCash
import PriceEval

/-! # Validity of all three gauge activity families -/
set_option maxHeartbeats 850000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start ConnectedCutoff
open scoped Classical ContDiff
noncomputable section
variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint} {f r : ℝ → ℝ}
variable {l σ κ γ b M C : ℝ}

theorem price_valid_mono {A : Activities G n} {u v y z : ℝ}
    (h : A.Valid a u v) (hy : u ≤ y) (hz : v ≤ z) : A.Valid a y z := by
  refine ⟨h.regular,h.forced,h.moves,?_,?_⟩
  · obtain ⟨t,ht,hx⟩ := h.boundE
    exact ⟨t,ht,fun x => ⟨(hx x).1,(hx x).2.1,(hx x).2.2.trans hy⟩⟩
  obtain ⟨t,ht,hx⟩ := h.boundK
  exact ⟨t,ht,fun x => ⟨(hx x).1,(hx x).2.1,(hx x).2.2.trans hz⟩⟩

theorem price_hard_valid (G : Gauge) (n : Side) (a : BudgetPoint) :
    (priceSheet G n 0 0).Valid a 0 0 := by
  have z (p : WilsonStartup.Cell n) (o : Site n) (_ : o ∈ touched p) :
      a.supBounds o (touched p) (priceCorrection G 0 0 p) 0 := by
    have he : priceCorrection G 0 0 p = 0 := by
      funext U
      simp [priceCorrection,priceFace]
    rw [he]
    exact zero_bound
  simpa using priceSheet_valid n (f:=0) contDiff_const rfl (by simp) le_rfl z

theorem pricePackets_valid (n : Side) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (hC : 0 ≤ C)
    (h : ∀ (p : WilsonStartup.Cell n) (o : Site n), o ∈ touched p →
      a.supBounds o (touched p) (priceCorrection G f (b*(1-D.direct)) p) C)
    (hr : Continuous r) (hD : Decent D a) (hM : 0 ≤ M)
    (hv : ∀ g : G.El, |r (G.chord g ^ 2)| ≤ Real.exp M)
    (hl : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b) :
    (pricePackets G n f r D a b).Valid a (Fintype.card PlaqAxes * (overhead a * C))
      (Real.exp γ - 1) := by
  have hvE := priceSheet_regular G n hf hf0 hf1 (b*(1-D.direct)) a
  exact ⟨⟨hvE.smooth,hvE.at_flat,hvE.vanish⟩,pricePackets_forced G n f hr hD b,
         pricePackets_moves G f r D a b,priceSheet_budget n hC h,pricePackets_bound f hD hM hv hl hc hb⟩

end
end Paper.Occupied
