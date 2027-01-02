import TargetThinAnnihilator.Suppression

/-! An onset uniform in the grid, the field and the label choices. The product of the list price and the squared population may grow polynomially in the separation. -/

namespace TargetThinAnnihilator
noncomputable section
open TargetThinGluino
open Filter Topology
theorem beyond {D a δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∃ X : ℝ, ∀ z ≥ X, ∀ (m r : ℕ) (A : ℝ), 0 ≤ A → δ * z ≤ r →
      (1 + A) * (m:ℝ)^2 ≤ D * z^a →
      (m:ℝ)^2 * penalty r ≤ 1 ∧
      602 * A * (m:ℝ)^2 * Real.exp (-rate * r) < ε := by
  have hp := rate_pos
  have hf := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (rate * δ)
    (mul_pos hp hδ)).const_mul (602 * D)
  rw [mul_zero] at hf
  obtain ⟨X,hX⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (lt_min zero_lt_one he)))
  refine ⟨X,fun z hz m r A hA hr hm => ?_⟩
  have hm' : (m:ℝ)^2 ≤ D * z^a := by
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ 1 + A)) hm
  have ha : A * (m:ℝ)^2 ≤ D * z^a :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ 1 + A) (sq_nonneg _)) hm
  have hd : 0 ≤ D * z^a := (sq_nonneg _).trans hm'
  have hl : Real.exp (-rate * r) ≤ Real.exp (-(rate * δ) * z) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hr hp.le]
  have hu : 602 * (D * z^a) * Real.exp (-(rate * δ) * z) < min 1 ε := by
    have hb : 602 * D * (z^a * Real.exp (-(rate * δ) * z)) < min 1 ε := hX z hz
    convert hb using 1
    ring
  constructor
  · calc
      _ ≤ (D * z^a) * (301 * Real.exp (-rate * r)) :=
        mul_le_mul hm' (penalty_exp r) (penalty_nonneg _) hd
      _ ≤ (D * z^a) * (602 * Real.exp (-(rate * δ) * z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num) hl (by positivity) (by norm_num)) hd
      _ = 602 * (D * z^a) * Real.exp (-(rate * δ) * z) := by ring
      _ ≤ 1 := (lt_min_iff.mp hu).1.le
  · rw [mul_assoc 602 A]
    exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hl
      (by positivity) (by positivity)) (lt_min_iff.mp hu).2

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.beyond
