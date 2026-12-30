import XuGap.FieldShell

/-!
# The extra inverse power in the weight-two displacement

The energy changes from E to r E and the transfer from s E to
s r E. The timelike projector still acts at physical energy E.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable {E r t s : ℝ}

theorem radial_power (hr : 0 < r) (he : 0 < E) {x C : ℝ}
    (h : r^(4:ℝ) * x ≤ C * (r*E)^((2:ℝ)+1) * √s) :
    x ≤ C * E^(3:ℝ) * √s * r⁻¹ := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr 4)
  refine h.trans_eq ?_
  rw [show (2:ℝ)+1 = 3 by norm_num,Real.mul_rpow hr.le he.le,
    show (4:ℝ) = 3+1 by norm_num,Real.rpow_add hr,Real.rpow_one]
  field_simp

theorem radial_ratio (hr : 0 < r) (he : 0 < E) (x : ℝ) :
    r⁻¹ * ((r^(4:ℝ)*x) / (r*E)^((2:ℝ)+1)) = x / E^(3:ℝ) := by
  rw [show (2:ℝ)+1 = 3 by norm_num, Real.mul_rpow hr.le he.le,
    show (4:ℝ) = 3+1 by norm_num,Real.rpow_add hr,Real.rpow_one]
  have hc := Real.rpow_pos_of_pos hr 3
  have hd := Real.rpow_pos_of_pos he 3
  field_simp [hc.ne',hd.ne']

theorem radial_energy_eventually (ht : 0 < t) :
    ∀ᶠ E : ℝ in 𝓝[>] 0, 0 < E ∧ E ≤ 1 ∧ t ∈ Set.Ioc 0 (log E⁻¹) := by
  have h : Tendsto (fun E : ℝ => log E⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [small_energy,h.eventually (eventually_ge_atTop t)] with E he hu
  exact ⟨he.1,he.2,ht,hu⟩

variable [CompleteSpace H] {χ : CompactTransfer} {v : Momentum}
    {R K : ℝ} {F : ℝ → ℝ → Momentum → H →L[ℂ] H}
    {M : ℝ → ℝ → ℝ → H →L[ℂ] H}

theorem radial_shell_estimate (p : TransferPatch χ v R)
    (a : ∀ t, 0 < t → EvenShellFamily (fun e => P (e / exp t)) Ω 2 K v (F t))
    (hi : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      IntervalIntegrable (M E s) volume 0 (log E⁻¹))
    (heq : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
      ∀ t ∈ Set.Ioc 0 (log E⁻¹), (↑(exp t^(4:ℝ)) : ℂ) • M E s t =
        shellRead χ.test (s*(exp t*E)) (F t (exp t*E))) :
    RadialShell P Ω S M := by
  obtain ⟨C,hc,h⟩ := p.even_bound (H := H) 2 K
  refine ⟨hi,⟨C,hc,fun E he hu s hs hv t ht ht' => ?_⟩,fun s hs hv t ht => ?_⟩
  · have he' := mul_pos (exp_pos t) he
    have hu' := radius_energy he ht'
    have b := h he' hu' hs ((a t ht).regular _ he' hu') ((a t ht).frame _ he' hu')
    rw [← heq E he hu s hs hv t ⟨ht,ht'⟩,
      norm_smul (↑(exp t^(4:ℝ)) : ℂ) (M E s t),Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (exp_pos t).le _)] at b
    rw [exp_neg]
    exact radial_power (exp_pos t) he b
  have ht' : Tendsto (fun E : ℝ => exp t*E) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (show Tendsto (fun E : ℝ => E) (𝓝[>] 0) (𝓝 0)
        from nhdsWithin_le_nhds).const_mul (exp t)
    filter_upwards [small_energy] with E he
    exact mul_pos (exp_pos t) he.1
  have hz := ((((a t ht).shell p S).strict s hs hv).comp ht').const_mul (exp t)⁻¹
  rw [mul_zero] at hz
  refine hz.congr' ?_
  filter_upwards [radial_energy_eventually ht] with E he
  simp only [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ (exp_pos t).ne',
    ← heq E he.1 he.2.1 s hs hv t he.2.2,smul_apply,
    map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (exp_pos t).le _)]
  exact radial_ratio (exp_pos t) he.1 _

end XuGap
