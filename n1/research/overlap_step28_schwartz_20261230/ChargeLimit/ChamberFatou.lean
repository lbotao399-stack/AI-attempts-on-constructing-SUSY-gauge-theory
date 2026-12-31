import ChargeLimit.ChamberMaps

/-! A uniform L¹ cost survives approximation, without an integrable
pointwise envelope or a uniform bound on the individual sectors. -/
open Filter MeasureTheory
open scoped Topology ENNReal
namespace ChargeLimit.Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S}

theorem fatou_cost {a : ℕ → S → ℂ} {v : S → ℂ} {p : ℕ → ℝ} {M : ℝ}
    (hm : ∀ i, Integrable (a i) P) (hp : Tendsto p atTop (𝓝 M))
    (hle : ∀ i, (∫ s, ‖a i s‖ ∂P) ≤ p i)
    (ht : ∀ᵐ s ∂P, Tendsto (fun i => a i s) atTop (𝓝 (v s))) :
    Integrable v P ∧ (∫ s, ‖v s‖ ∂P) ≤ M := by
  have hv := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hm i).aestronglyMeasurable) ht
  have hb : (∫⁻ s, ‖v s‖ₑ ∂P) ≤ ENNReal.ofReal M := by
    calc
      _ = ∫⁻ s, liminf (fun i => ‖a i s‖ₑ) atTop ∂P := lintegral_congr_ae
        (ht.mono fun _ h => h.enorm.liminf_eq.symm)
      _ ≤ liminf (fun i => ∫⁻ s, ‖a i s‖ₑ ∂P) atTop :=
        lintegral_liminf_le' (fun i => (hm i).aemeasurable.enorm)
      _ ≤ liminf (fun i => ENNReal.ofReal (p i)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i => by
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hm i)]
          exact ENNReal.ofReal_le_ofReal (hle i))
      _ = _ := (ENNReal.tendsto_ofReal hp).liminf_eq
  have hi : Integrable v P :=
    ⟨hv,hasFiniteIntegral_iff_enorm.mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hM : 0 ≤ M := ge_of_tendsto hp (Eventually.of_forall fun i =>
    (integral_nonneg fun _ => norm_nonneg _).trans (hle i))
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at hb
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hM).mp hb⟩

end ChargeLimit.Ordered
