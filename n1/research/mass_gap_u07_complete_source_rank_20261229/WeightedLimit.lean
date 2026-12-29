import VacuumRank.FiniteLaw

/-! The test level is chosen once per requested accuracy.
The cutoff then moves with this test held fixed. -/

open Filter
open scoped Topology

namespace VacuumRank

theorem divide_bound {p m b c e : ℝ}
    (hc : 0 < c) (hm : c ≤ m) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : p * (m^2/2) ≤ b + m*e) :
    p ≤ 2*b/c^2 + 2*e/c := by
  have hp : 0 < m := hc.trans_le hm
  have hh : p ≤ 2*b/m^2 + 2*e/m := by
    refine (le_div_iff₀ (by positivity : 0 < m^2/2)).2 h |>.trans ?_
    apply le_of_eq
    field_simp
    ring
  exact hh.trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
    (div_le_div_of_nonneg_left (by positivity) hc hm))

/-- A finite subset can have arbitrary total mass, including zero. -/
theorem subset_limit {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (test : ∀ ε : ℝ, 0 < ε →
      ∃ (c b : ℝ) (m e : ℕ → ℝ), 0 < c ∧ 0 ≤ b ∧ 2*b/c^2 < ε ∧
        Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, c ≤ m n ∧ 0 ≤ e n ∧
          p n * ((m n)^2/2) ≤ b + m n * e n) :
    Tendsto p atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hp n), ?_⟩
  intro ε hε
  obtain ⟨c,b,m,e,hc,hb,hε',he,h⟩ := test ε hε
  have h1 : Tendsto (fun n => 2*b/c^2 + 2*e n/c) atTop (𝓝 (2*b/c^2)) := by
    simpa using (((he.const_mul 2).div_const c).const_add (2*b/c^2))
  filter_upwards [h, h1.eventually_lt_const hε'] with n hn hl
  exact lt_of_le_of_lt (divide_bound hc hn.1 hb hn.2.1 hn.2.2) hl

/-- Odd subsets are controlled by their total mass. Even subsets
use the quadratic estimate. Both sums dominate the actual variation. -/
theorem full_limit {α : Type} [Fintype α] (odd : α → Prop)
    (p w : α → ℕ → ℝ) (V : ℕ → ℝ)
    (hp : ∀ i n, 0 ≤ p i n) (hv : ∀ n, 0 ≤ V n)
    (hd : ∀ n, V n ≤ ∑ i, p i n)
    (ho : ∀ i, odd i → (∀ n, p i n ≤ w i n) ∧ Tendsto (w i) atTop (𝓝 0))
    (he : ∀ i, ¬ odd i → ∀ ε : ℝ, 0 < ε →
      ∃ (c b : ℝ) (m e : ℕ → ℝ), 0 < c ∧ 0 ≤ b ∧ 2*b/c^2 < ε ∧
        Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, c ≤ m n ∧ 0 ≤ e n ∧
          p i n * ((m n)^2/2) ≤ b + m n * e n) :
    Tendsto V atTop (𝓝 0) := by
  have hl : ∀ i, Tendsto (p i) atTop (𝓝 0) := by
    intro i
    by_cases h : odd i
    · exact squeeze_zero' (Eventually.of_forall (hp i))
        (Eventually.of_forall (ho i h).1) (ho i h).2
    · exact subset_limit (hp i) (he i h)
  refine squeeze_zero' (Eventually.of_forall hv) (Eventually.of_forall hd) ?_
  simpa using tendsto_finset_sum (f := p) (a := fun _ => (0:ℝ))
    Finset.univ (fun i _ => hl i)

end VacuumRank

#print axioms VacuumRank.divide_bound
#print axioms VacuumRank.subset_limit
#print axioms VacuumRank.full_limit
