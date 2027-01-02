import TargetThinOrders.Mixture

/-! No single probe of subexponentially small inverse cost controls these averaged ratios. The example concerns spectra, with no assertion that a gauge ensemble realizes the mixture. -/

namespace TargetThinOrders
noncomputable section
open Filter Polynomial TargetThinPolynomials
open scoped Topology
theorem no_probe {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (hi : slow (fun n => (n : ℝ)) (fun n => (s n)⁻¹)) :
    ¬slow (fun n => (n : ℝ)) (fun n => (mixture n).eval (s n)) := by
  intro h
  obtain ⟨n,hn,hp,hi',h'⟩ :=
    ((eventually_ge_atTop 4).and (hs.and ((hi (1/8) (by norm_num)).and
      (h 1 (by norm_num))))).exists
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : Real.exp (-(1/8 * (n : ℝ))) ≤ s n := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) hp).mpr ((le_abs_self _).trans hi')
  have hq : Real.exp (1 * (n : ℝ)) <
      Real.exp ((n : ℝ)^2) * Real.exp (-(1/8 * (n : ℝ))) ^ (2*(n+1)) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_lt_exp]
    push_cast
    nlinarith
  have ha : Real.exp (1 * (n : ℝ)) <
      Real.exp ((n : ℝ)^2) * s n ^ (2*(n+1)) :=
    hq.trans_le (by gcongr)
  dsimp only at h'
  rw [mixture_eval,Real.norm_eq_abs] at h'
  linarith [le_abs_self (1 + Real.exp ((n : ℝ)^2) * s n ^ (2*(n+1)))]

end
end TargetThinOrders

#print axioms TargetThinOrders.no_probe
