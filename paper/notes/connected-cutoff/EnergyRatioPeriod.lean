import EnergyRatio
import EnergyTrace

/-! # Physical volume comparison from a single matching ratio per period

The first boxes supply a positive value. Each comparison with the preceding
period needs just one matching pair of parameters to propagate positivity.
The endpoint estimate uses the translated point of the smaller volume.
-/
set_option autoImplicit false
namespace Paper
open MeasureTheory Set
noncomputable section

theorem energy_ratio_hierarchy {a b : ℝ} (hab : a ≤ b) {k : ℕ} (hk : 0 < k)
    (V : ℕ → ℝ) (r : ℕ → ℕ → ℝ → ℝ) (κ : ℕ → ℝ → ℝ) (e : ℕ → ℕ → ℝ → ℝ)
    (hV : ∀ i, 0 < V i) (hr : ∀ i l, ContinuousOn (r i l) (Icc a b))
    (hn : ∀ i l x, x ∈ Icc a b → 0 ≤ r i l x ∧ r i l x ≤ 1)
    (hg : ∀ i l, IntegrableOn (fun t => 4 * κ i t * e i l t) (Icc a b))
    (hd : ∀ i l, ∃ S : Set ℝ, IsClosed S ∧ S.Countable ∧
      ∀ x ∈ Ioo a b, x ∉ S → 0 < r i l x →
        HasDerivAt (energyTraceDeficit (V i) (r i l)) (4 * κ i x * e i l x) x)
    (hfirst : ∀ i < k, ∀ l, ∃ x ∈ Icc a b, 0 < r i l x)
    (hmove : ∀ i l, ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, r (i+k) l x = r i (l+1) y) :
    ∀ i l, (∀ x ∈ Icc a b, 0 < r i l x ∧ 0 ≤ energyTraceDeficit (V i) (r i l) x) ∧
      AbsolutelyContinuousOnInterval (energyTraceDeficit (V i) (r i l)) a b ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        energyTraceDeficit (V i) (r i l) y - energyTraceDeficit (V i) (r i l) x =
          ∫ t in Icc x y, 4 * κ i t * e i l t := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro l
    have hpos : ∃ x ∈ Icc a b, 0 < r i l x := by
      by_cases hi : i < k
      · exact hfirst i hi l
      obtain ⟨x,hx,y,hy,hxy⟩ := hmove (i-k) l
      rw [Nat.sub_add_cancel (by omega : k ≤ i)] at hxy
      exact ⟨x,hx,hxy.symm ▸ ((ih (i-k) (by omega) (l+1)).1 y hy).1⟩
    obtain ⟨S,hc,hs,h⟩ := hd i l
    obtain ⟨hp,hu,ht⟩ := energy_ratio_positive hab (hV i) (hr i l)
      (fun x hx => (hn i l x hx).1) hpos
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hg i l)) hc hs h
    refine ⟨fun x hx => ⟨hp x hx,?_⟩,hu,fun x hx y hy hxy => ?_⟩
    · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (hV i).le))
        (Real.log_nonpos (hn i l x hx).1 (hn i l x hx).2)
    · rw [ht x hx y hy,intervalIntegral.integral_of_le hxy,integral_Icc_eq_integral_Ioc]

theorem energy_ratio_first_box {V θ b : ℝ} (hV : 0 < V) (hθ : 0 < θ)
    {r : ℕ → ℝ → ℝ} (hr : ∀ l, θ ≤ r l b) :
    BddAbove (range (fun l => energyTraceDeficit V (r l) b)) := by
  refine ⟨-V⁻¹ * Real.log θ,?_⟩
  rintro _ ⟨l,rfl⟩
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hθ (hr l)) (neg_nonpos.mpr (inv_nonneg.mpr hV.le))

/-- The coefficient in front of the smaller-box deficit is the exact
physical volume ratio. Only the earlier energy's negative part enters. -/
theorem energy_ratio_compare {V W b y : ℝ} (hV : 0 < V) (hW : 0 < W)
    {r R κ e : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ}
    (hmove : R b = r y)
    (ht : energyTraceDeficit V r b - energyTraceDeficit V r y = ∫ t in Icc y b, 4 * κ t * e t)
    (hle : volume.restrict (Icc y b) ≤ μ)
    (he : Integrable e μ) (hf : IntegrableOn (fun x => 4 * κ x * e x) (Icc y b))
    (hκ : ∀ᵐ x ∂volume.restrict (Icc y b), 0 ≤ κ x ∧ κ x ≤ K) (hK : 0 ≤ K) :
    energyTraceDeficit W R b ≤ V / W *
      (energyTraceDeficit V r b + 4*K * (∫ x, max (-e x) 0 ∂μ)) := by
  have h := energy_trace_move hle he hf hκ hK
  rw [← ht] at h
  have heq : energyTraceDeficit W R b = V / W * energyTraceDeficit V r y := by
    unfold energyTraceDeficit
    rw [hmove]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hV.le hW.le)

end
end Paper
