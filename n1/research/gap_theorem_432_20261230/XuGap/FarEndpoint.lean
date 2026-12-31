import XuGap.FieldShell

/-!
# The far endpoint at separation E⁻¹

There is an entire extra factor of E. The timelike estimate here
needs no uniform little-oh estimate for a field at a moving site.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

omit [InnerProductSpace ℂ H] in
theorem endpoint_power {x C E s : ℝ} (he : 0 < E)
    (h : (E⁻¹)^((9:ℝ)/2) * x ≤ C * s^((3:ℝ)/2)) :
    x ≤ C * E^((9:ℝ)/2) * s^((3:ℝ)/2) := by
  rw [Real.inv_rpow he.le,inv_mul_eq_div,div_le_iff₀ (Real.rpow_pos_of_pos he _)] at h
  exact h.trans_eq (by ring)

theorem ShellEstimate.of_extra (hp : ∀ E, 0 < E → ‖P E‖ ≤ 1)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      ‖A E s‖ ≤ C * E^(a+1) * s^b) : ShellEstimate P Ω S a b A := by
  refine ⟨⟨C,hc,fun E he hu s hs ht => ?_⟩,fun s hs ht => ?_⟩
  · exact (h E he hu s hs ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he hu
        (le_add_of_nonneg_right zero_le_one)) hc) (by positivity))
  have hz : Tendsto (fun E : ℝ => C*s^b*‖Ω‖ * E) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul (C*s^b*‖Ω‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [small_energy] with E he
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
  filter_upwards [small_energy] with E he
  rw [div_le_iff₀ (Real.rpow_pos_of_pos he.1 _)]
  refine (vacuumRead_bound (A E s) (hp E he.1) Ω).trans
    ((mul_le_mul_of_nonneg_right (h E he.1 he.2 s hs ht) (norm_nonneg _)).trans_eq ?_)
  rw [Real.rpow_add he.1,Real.rpow_one]
  ring

variable [CompleteSpace H] {χ : CompactTransfer} {v : Momentum}
    {R K j : ℝ} {F : ℝ → Momentum → H →L[ℂ] H}

theorem far_shell_bound (p : TransferPatch χ v R)
    (a : ∀ E : ℝ, 0 < E → E ≤ 1 → OddBoost 1 j K (F E))
    (heq : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      (↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) • A E s = shellRead χ.test s (F E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      ‖A E s‖ ≤ C * E^((9:ℝ)/2) * s^((3:ℝ)/2) := by
  refine ⟨|oddPatchCost χ.test K R|,abs_nonneg _,?_⟩
  intro E he hu s hs ht
  have h := (a E he hu).bound zero_lt_one le_rfl hs p.pos p.bdd
  rw [← heq E he hu s hs ht,exp_log (inv_pos.mpr he),
    norm_smul (↑(E⁻¹^((9:ℝ)/2)) : ℂ) (A E s),Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ E⁻¹^((9:ℝ)/2)),
    Real.one_rpow,mul_one,div_one] at h
  exact endpoint_power he (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))

theorem far_shell_estimate (p : TransferPatch χ v R)
    (hp : ∀ E, 0 < E → ‖P E‖ ≤ 1)
    (a : ∀ E : ℝ, 0 < E → E ≤ 1 → OddBoost 1 j K (F E))
    (heq : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      (↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) • A E s = shellRead χ.test s (F E)) :
    ShellEstimate P Ω S (7/2) (3/2) A := by
  obtain ⟨C,hc,h⟩ := far_shell_bound p a heq
  apply ShellEstimate.of_extra hp hc
  norm_num
  exact h

end XuGap
