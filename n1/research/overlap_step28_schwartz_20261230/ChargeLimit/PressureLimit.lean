import ChargeLimit.MatchedVolumes

/-! The negative area controls both branches of the energy in the
limit. Even the displacement can vary with both cutoffs. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {B : ℕ → ℕ → Box a b}
namespace Matching
variable {m : ℕ} {ρ lo hi : ℝ} (h : Matching B m ρ lo hi)
    (bound : ∃ K, ∀ i l, (B i l).negative ≤ K)
    (hn : Vanishes (fun i l => (B i l).negative))
include h bound hn

lemma endpoint_limit : Vanishes (fun i l => (B i l).pressure b) :=
  (h.recurrence bound).vanishes (hn.scale h.hi_pos)

theorem uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l, ∀ x ∈ Icc a b,
    0 ≤ (B i l).pressure x ∧ (B i l).pressure x ≤ ε := by
  intro ε he
  filter_upwards [((h.endpoint_limit bound hn).add (hn.scale h.hi_pos)) ε he] with i hi
  exact fun l _ hx => ⟨(B i l).nonnegative (h.endpoint i l) hx,(h.shift i l hx).trans (hi l)⟩

theorem mass : Vanishes (fun i l => (B i l).mass) := by
  have hu := (h.endpoint_limit bound hn).scale (inv_pos.mpr h.positive)
  refine (hu.add (hn.scale zero_lt_two)).mono fun i l => ?_
  refine ((B i l).mass_bound (h.endpoint i l) h.interval.le).trans ?_
  rw [inv_mul_eq_div]
  exact add_le_add_left (div_le_div_of_nonneg_left
    ((B i l).nonnegative (h.endpoint i l) (right_mem_Icc.mpr h.interval.le))
    h.positive (h.rates i l).1) _

theorem vanishing (l : ℕ → ℕ) : Tendsto (fun i => ∫ s in Ioc a b,
    |(B i (l i)).energy s|) atTop (𝓝 0) :=
  (h.mass bound hn).along (fun i j => (B i j).mass_nonneg) l

end Matching
end ChargeLimit.Selection
