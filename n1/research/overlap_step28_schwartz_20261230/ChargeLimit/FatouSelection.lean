import ChargeLimit.NoRatioZero

/-! A single Fatou argument gives a bounded subsequence at almost
every displacement. The indices can depend on the displacement. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
open scoped ENNReal

theorem bounded_subsequence {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {C : ℝ} (hp : ∀ n x, 0 ≤ f n x) (hi : ∀ n, Integrable (f n) μ)
    (hb : ∀ n, (∫ x, f n x ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∃ R : ℝ, 0 < R ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n, f (σ n) x ≤ R := by
  let g (n : ℕ) (x : X) := ENNReal.ofReal (f n x)
  let u (x : X) := liminf (fun n => g n x) atTop
  have hg (n) : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hm : AEMeasurable u μ := by
    simp only [u,liminf_eq_iSup_iInf_of_nat']
    exact AEMeasurable.iSup fun n => AEMeasurable.iInf fun i => hg (i+n)
  have hu : (∫⁻ x, u x ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ liminf (fun n => ∫⁻ x, g n x ∂μ) atTop := lintegral_liminf_le' hg
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal C) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards with n
        dsimp only [g]
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
      _ = _ := liminf_const _
  filter_upwards [ae_lt_top' hm (hu.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
  let R := (u x).toReal+1
  have he : 0 < R := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have ht : liminf (fun n => g n x) atTop < ENNReal.ofReal R :=
    (ENNReal.lt_ofReal_iff_toReal_lt hx.ne).mpr (lt_add_one _)
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h:=ht))
  exact ⟨R,he,σ,hσ,fun n => ((ENNReal.ofReal_lt_ofReal_iff he).mp (hs n)).le⟩

end ChargeLimit.Selection
