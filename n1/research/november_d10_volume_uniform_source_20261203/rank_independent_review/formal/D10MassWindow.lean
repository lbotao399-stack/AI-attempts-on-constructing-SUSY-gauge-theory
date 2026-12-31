import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Scalar part of the mass continuation on the fixed flux background.
The Wilson gap bound and the background's commutator estimate are inputs. -/
namespace D10Review

open Filter

/-- A single period, with no ordering assumption on the two masses.
`C` bounds the flux integers and `ε` bounds the signed commutators. -/
theorem strict_gap_between_masses {N C d ε s : ℝ} (hN : 0 < N)
    (hstart : 336 * C < N) (hend : 336 * C < N ^ 2 * d)
    (hε : ε < 8 * C / N ^ 2) (hs : min (1 / N) d ≤ s) :
    0 < s - 42 * ε := by
  have hN2 : 0 < N ^ 2 := sq_pos_of_pos hN
  have hmul : ε * N ^ 2 < 8 * C := (lt_div_iff₀ hN2).mp hε
  have h₁ : 42 * ε < 1 / N := by
    apply (lt_div_iff₀ hN).2
    by_contra! h
    nlinarith only [hmul, hstart, mul_le_mul_of_nonneg_right h hN.le]
  have h₂ : 42 * ε < d := by
    by_contra! h
    nlinarith only [hmul, hend, mul_le_mul_of_nonneg_right h hN2.le]
  exact sub_pos.mpr (lt_of_lt_of_le (lt_min h₁ h₂) hs)

/-- Along any refinement family tending to infinity, the Wilson lower bound
is strictly positive through the entire closed interval of continuation. -/
theorem eventually_mass_continuation {ι : Type*} {l : Filter ι}
    (N d ε : ι → ℝ) (C : ℝ)
    (hN : Tendsto N l atTop)
    (hNd : Tendsto (fun i => (N i) ^ 2 * d i) l atTop)
    (hcap : ∀ᶠ i in l, 0 < d i ∧ d i ≤ 1 / 2592)
    (hε : ∀ᶠ i in l, ε i < 8 * C / (N i) ^ 2) :
    ∀ᶠ i in l, ∀ s : ℝ,
      min (1 / N i) (d i) ≤ s → s ≤ max (1 / N i) (d i) →
      0 < s ∧ s ≤ 1 ∧ 0 < s - 42 * ε i := by
  filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℝ)),
    hN.eventually (eventually_gt_atTop (336 * C)),
    hNd.eventually (eventually_gt_atTop (336 * C)), hcap, hε]
    with i hi hstart hend hd hεi
  intro s hslo hshi
  have hi' : 0 < N i := lt_of_lt_of_le zero_lt_one hi
  have hinv : 1 / N i ≤ 1 := (div_le_iff₀ hi').2 (by simpa using hi)
  exact ⟨lt_of_lt_of_le (lt_min (one_div_pos.mpr hi') hd.1) hslo,
    hshi.trans (max_le hinv (hd.2.trans (by norm_num))),
    strict_gap_between_masses hi' hstart hend hεi hslo⟩

#print axioms strict_gap_between_masses
#print axioms eventually_mass_continuation

end D10Review
