import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite cutoff and clipped-source bookkeeping; no physical limit proved here. -/
namespace D06CriticalCutoff169

theorem sliding_rate (γ : ℚ) (hγ : γ < 1/2) :
    2*γ < 1 ∧ γ < 1/2 ∧ 1+γ < 3/2 := by
  exact ⟨by linarith, hγ, by linarith⟩

theorem spectral_contact_scale (β d u : ℚ) (hb : β ≠ 0) (hd : d ≠ 0)
    (hu : u = d/β) : 1/(β*u) = 1/d := by
  rw [hu]
  field_simp [hb, hd]

theorem clipped_factor (s u : ℚ) : s ≤ max s u ∧ u ≤ max s u :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem paired_product_continuation (s t u : ℚ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    s*u ≤ max s u * max t u :=
  mul_le_mul (le_max_left _ _) (le_max_right _ _) hu
    (le_trans hs (le_max_left _ _))

theorem inverse_log_price (t : ℚ) : (1/2 : ℚ) - t > 0 ↔ t < 1/2 := by
  constructor <;> intro h <;> linarith

theorem mass_unit_conversion (β m g : ℚ) (h : β*g = 4) :
    (-m)*β = 4*(-m)/g := by
  have hg : g ≠ 0 := by intro q; rw [q, mul_zero] at h; norm_num at h
  apply (eq_div_iff hg).2
  nlinarith [congrArg (fun x : ℚ => (-m)*x) h]

#print axioms sliding_rate
#print axioms spectral_contact_scale
#print axioms clipped_factor
#print axioms paired_product_continuation
#print axioms inverse_log_price
#print axioms mass_unit_conversion

end D06CriticalCutoff169
