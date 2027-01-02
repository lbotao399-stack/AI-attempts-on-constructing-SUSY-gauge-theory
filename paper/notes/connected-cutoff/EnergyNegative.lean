import EnergySelection
import EnergyPeriods

/-! # Removing large deficits uniformly over the auxiliary hierarchy

Uniform sign control is only used where the compensated deficit is bounded.
The positive tail is paid for by the two supplied integral moments.
-/
namespace Paper
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem negative_deficit_bound {e d b ε : ℝ} (hε : 0 ≤ ε)
    (h : d ≤ 2*b → -e ≤ ε) :
    max (-e) 0 ≤ ε + Real.exp (-b) * (e^2 + Real.exp d) := by
  have hp := Real.exp_pos (-b)
  have hn : 0 ≤ Real.exp (-b) * (e^2 + Real.exp d) := by positivity
  refine max_le ?_ (by linarith)
  by_cases hd : d ≤ 2*b
  · exact (h hd).trans (le_add_of_nonneg_right hn)
  have he : Real.exp b ^ 2 ≤ Real.exp d := by
    rw [sq,← Real.exp_add,Real.exp_le_exp]; linarith
  have ht : -e ≤ Real.exp (-b) * (e^2 + Real.exp d) := by
    rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)]
    nlinarith [sq_nonneg (e + Real.exp b),sq_nonneg (e - Real.exp b)]
  exact ht.trans (le_add_of_nonneg_left hε)

theorem energy_negative_tail {e D : X → ℝ} {c b ε L : ℝ} (hε : 0 ≤ ε)
    (he : Integrable e μ) (hi : Integrable (fun x => e x ^ 2) μ)
    (hd : Integrable (fun x => Real.exp (c * D x)) μ)
    (hl : (∫ x, e x^2 ∂μ) + (∫ x, Real.exp (c * D x) ∂μ) ≤ L)
    (h : ∀ᵐ x ∂μ, c * D x ≤ 2*b → -e x ≤ ε) :
    (∫ x, max (-e x) 0 ∂μ) ≤ μ.real univ * ε + Real.exp (-b) * L := by
  have hu := (integrable_const (μ:=μ) ε).add ((hi.add hd).const_mul (Real.exp (-b)))
  refine (integral_mono_ae he.neg_part hu
    (h.mono fun x hx => negative_deficit_bound hε hx)).trans ?_
  rw [integral_add' (integrable_const _) ((hi.add hd).const_mul _),
    integral_const,smul_eq_mul,integral_const_mul,integral_add' hi hd]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)

variable (e D : ℕ → ℕ → X → ℝ) {c L : ℝ}
    (hc : 0 < c) (he : ∀ i l, Integrable (e i l) μ)
    (hi : ∀ i l, Integrable (fun x => e i l x ^ 2) μ)
    (hd : ∀ i l, Integrable (fun x => Real.exp (c * D i l x)) μ)
    (hl : ∀ i l, (∫ x, e i l x^2 ∂μ) + (∫ x, Real.exp (c * D i l x) ∂μ) ≤ L)
    (hs : ∀ B ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l, ∀ᵐ x ∂μ, D i l x ≤ B → -e i l x ≤ ε)
include hc he hi hd hl hs

theorem energy_negative_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ l, (∫ x, max (-e i l x) 0 ∂μ) ≤ δ := by
  have ht : Tendsto (fun b : ℝ => Real.exp (-b) * L) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const L
  obtain ⟨b,hb⟩ := (ht.eventually (gt_mem_nhds (half_pos hδ))).exists
  let ε := (δ/2)/(μ.real univ+1)
  have hv : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hε : 0 < ε := by unfold ε; positivity
  have hv' : μ.real univ * ε ≤ δ/2 := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hs (2*b/c) ε hε] with i h
  intro l
  refine (energy_negative_tail hε.le (he i l) (hi i l) (hd i l) (hl i l)
    (b:=b) ?_).trans (by linarith)
  exact (h l).mono fun x hx hdx => hx ((le_div_iff₀ hc).mpr (by rwa [mul_comm]))

theorem energy_negative_sup :
    Tendsto (fun i => ⨆ l, ∫ x, max (-e i l x) 0 ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => ?_,fun r hr => ?_⟩
  · exact Eventually.of_forall fun i => hr.trans_le (Real.sSup_nonneg (by
      rintro _ ⟨l,rfl⟩
      exact integral_nonneg fun _ => le_max_right _ _))
  filter_upwards [energy_negative_uniform e D hc he hi hd hl hs _ (half_pos hr)] with i h
  exact (ciSup_le h).trans_lt (half_lt_self hr)

end
end Paper
