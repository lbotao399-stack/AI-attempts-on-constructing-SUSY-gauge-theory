import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace AttenuatedOldCash
open Finset

/-- Discarding the old warning rows cannot increase the original Cash fare. -/
theorem restrict_nonwarning {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (warn : ι → Prop) [DecidablePred warn]
    (hn : ∀ i ∈ s, 0 ≤ w i) {goal : ℝ} (hg : ∑ i ∈ s, w i ≤ goal) :
    ∑ i ∈ s.filter (fun i => ¬warn i), w i ≤ goal := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i hi _ => hn i hi)).trans hg

/-- The new warning alphabet is priced on its real label census; a nonempty
root contributes no more than the maximum individual tariff times that count. -/
theorem census_warning {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (m : ℕ) {price : ℝ} (hp : 0 ≤ price)
    (hm : s.card ≤ m) (hw : ∀ i ∈ s, w i ≤ price) :
    ∑ i ∈ s, w i ≤ (m : ℝ) * price := by
  calc
    _ ≤ ∑ i ∈ s, price := Finset.sum_le_sum hw
    _ = (s.card : ℝ) * price := by simp
    _ ≤ (m : ℝ) * price := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hp

/-- Once the rate proof supplies two independently priced root sums, a new
joint alarm receipt can replace the old price, without dividing by it. -/
theorem replacement_budget {old warn goal alarm theta : ℝ}
    (ho : old ≤ goal) (hw : warn ≤ alarm)
    (hg : goal ≤ theta/2) (ha : alarm ≤ theta/2) :
    old + warn ≤ theta := by linarith

/-- One quote: four optional allocations, plus packet budget. This is the
finite numerical portion of the two-reserve estimate. -/
theorem common_margin {v δ δ' θ old scalar src score packet : ℝ}
    (hv : 0 < v) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hθ : 0 ≤ θ) (h1 : θ ≤ δ / (64*v)) (h2 : θ ≤ δ' / (128*v))
    (ho : old ≤ θ) (hs : scalar ≤ θ) (hsrc : src ≤ θ)
    (hc : score ≤ θ) (hp : packet ≤ θ) :
    old+scalar+src+score ≤ δ/(16*v) ∧
    4*v*(old+scalar+src+score+packet)/δ ≤ (5:ℝ)/16 ∧
    4*v*(8*θ)/δ' ≤ (1:ℝ)/4 := by
  have ha : old+scalar+src+score ≤ 4*θ := by linarith
  have hb : old+scalar+src+score+packet ≤ 5*θ := by linarith
  have hc1 : θ*(64*v) ≤ δ := (le_div_iff₀ (by positivity)).mp h1
  have hc2 : θ*(128*v) ≤ δ' := (le_div_iff₀ (by positivity)).mp h2
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have he := mul_le_mul_of_nonneg_right ha (show 0 ≤ 16*v by positivity)
    nlinarith
  constructor
  · apply (div_le_iff₀ hδ).mpr
    have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*v by positivity)
    nlinarith
  · apply (div_le_iff₀ hδ').mpr
    nlinarith

#print axioms restrict_nonwarning
#print axioms census_warning
#print axioms replacement_budget
#print axioms common_margin

end AttenuatedOldCash
