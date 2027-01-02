import PriceLocal
import PriceCash

/-! # Inventory-only admission for use before the native strict clamp -/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start
open scoped Classical
noncomputable section

variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint}
variable {l σ κ γ b M : ℝ} {r : ℝ → ℝ}

/-- The unmasked coefficient tests its inventory. The complement of
the inventory in the support is tested separately by the clamp. -/
def priceLive (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ) (X : Support n)
    (V : Config G n) : ℝ :=
  if X ⊆ flags a.threshold V then
    Real.exp (-b * charge D a X V) * priceAttach r X V else 0

theorem priceLive_local (r : ℝ → ℝ) (hD : Decent D a) (ha : 6 ≤ a.B) (b : ℝ)
    (X : Support n) : LocalOn (region a X) (priceLive (G:=G) r D a b X) := by
  intro U V h
  simp only [priceLive,price_flag_subset hD.radius X U V h,price_charge_local hD ha X U V h,
    priceAttach_local r hD.radius X U V h]

theorem priceLive_gauge (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (X : Support n) : GaugeInvariant (priceLive (G:=G) r D a b X) := by
  intro k U
  simp only [priceLive,gauge_flags,charge_gauge,priceAttach_gauge]

theorem priceLive_meas (hr : Continuous r) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (X : Support n) : Measurable (priceLive (G:=G) r D a b X) := by
  have hp : MeasurableSet {U : Config G n | X ⊆ flags a.threshold U} := by
    rw [show {U : Config G n | X ⊆ flags a.threshold U} =
        ⋂ x ∈ X, {U : Config G n | x ∈ flags a.threshold U} by ext; simp [Finset.subset_iff]]
    exact MeasurableSet.biInter X.countable_toSet fun x _ => (flags_open x _).measurableSet
  exact Measurable.ite hp
    ((Real.continuous_exp.measurable.comp (measurable_const.mul (charge_measurable ..))).mul
      (priceAttach_measurable hr X)) measurable_const

theorem priceLive_protect (r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (X : Support n) (V : Config G n) (h : priceLive r D a b X V ≠ 0) :
    X ⊆ flags a.threshold V := by
  by_contra he
  exact h (if_neg he)

theorem priceLive_bound (hD : Decent D a) (hM : 0 ≤ M)
    (hr : ∀ g : G.El, |r (G.chord g ^ 2)| ≤ Real.exp M)
    (h : Loan a l σ κ γ) (hc : 24*M ≤ κ) (hb : l ≤ b)
    (X : Support n) (V : Config G n) :
    |priceLive r D a b X V| ≤ Real.exp (-σ * (X.card : ℝ)) := by
  unfold priceLive
  split
  · next hv =>
      have hq := charge_price D a hD V X hv
      have h0 := h.slope
      have hl := mul_le_mul hb hq (mul_nonneg (Nat.cast_nonneg _) (gain_pos _).le) (h0.trans hb)
      have ht := mul_le_mul_of_nonneg_right (show 24*M+σ ≤ l*gain a from
        (add_le_add_left hc _).trans h.allows) (Nat.cast_nonneg (α:=ℝ) X.card)
      rw [abs_mul,abs_of_pos (Real.exp_pos _),← Real.norm_eq_abs (priceAttach r X V)]
      refine (mul_le_mul_of_nonneg_left (priceAttach_bound hM hr X V) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [hl,ht]
  rw [abs_zero]
  exact (Real.exp_pos _).le

end
end Paper.Occupied
