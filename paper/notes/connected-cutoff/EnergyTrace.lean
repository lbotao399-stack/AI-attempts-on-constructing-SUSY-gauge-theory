import EnergyNegative

/-! # A single endpoint of the trace ratio controls the absolute energy

The measure ν is the working parameter interval. The measure μ is
the enclosing interval used for the comparison of two volumes.
-/
namespace Paper
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

theorem energy_negative_bound [IsFiniteMeasure μ] {e : X → ℝ} {L : ℝ}
    (he : Integrable e μ) (hi : Integrable (fun x => e x ^ 2) μ)
    (hl : (∫ x, e x ^ 2 ∂μ) ≤ L) :
    (∫ x, max (-e x) 0 ∂μ) ≤ L + μ.real univ := by
  have hc := integrable_const (μ:=μ) (1:ℝ)
  refine (integral_mono he.neg_part (hi.add hc) (fun x => ?_)).trans ?_
  · change max (-e x) 0 ≤ e x ^ 2 + 1
    exact max_le (by nlinarith [sq_nonneg (e x+1)]) (by positivity)
  rw [integral_add' hi hc,integral_const,smul_eq_mul,mul_one]
  exact add_le_add hl le_rfl

theorem energy_trace_l1 (hle : ν ≤ μ) {e κ : X → ℝ} {c K : ℝ}
    (he : Integrable e μ) (hf : Integrable (fun x => 4*κ x*e x) ν)
    (hc : 0 < c) (hκ : ∀ᵐ x ∂ν, c ≤ κ x ∧ κ x ≤ K)
    (hK : c ≤ K) :
    4*c * (∫ x, |e x| ∂ν) ≤
      (∫ x, 4*κ x*e x ∂ν) + 8*K * (∫ x, max (-e x) 0 ∂μ) := by
  have hn := integral_mono_measure hle
    (ae_of_all μ (fun x => le_max_right (-e x) 0)) he.neg_part
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (by norm_num) (hc.le.trans hK))))
  rw [← integral_const_mul,← integral_const_mul,← integral_add hf
    ((he.neg_part.mono_measure hle).const_mul _)]
  refine integral_mono_ae ((he.abs.mono_measure hle).const_mul _)
    (hf.add ((he.neg_part.mono_measure hle).const_mul _)) ?_
  filter_upwards [hκ] with x hx
  change 4*c * |e x| ≤ 4*κ x*e x + 8*K * max (-e x) 0
  rcases le_total 0 (e x) with hy|hy
  · rw [abs_of_nonneg hy,max_eq_right (neg_nonpos.mpr hy)]
    nlinarith [mul_le_mul_of_nonneg_right hx.1 hy]
  rw [abs_of_nonpos hy,max_eq_left (neg_nonneg.mpr hy)]
  nlinarith [mul_le_mul_of_nonpos_right hx.2 hy,mul_le_mul_of_nonpos_right hK hy]

theorem energy_trace_move (hle : ν ≤ μ) {e κ : X → ℝ} {K : ℝ}
    (he : Integrable e μ) (hf : Integrable (fun x => 4*κ x*e x) ν)
    (hκ : ∀ᵐ x ∂ν, 0 ≤ κ x ∧ κ x ≤ K)
    (hK : 0 ≤ K) :
    -(∫ x, 4*κ x*e x ∂ν) ≤ 4*K * (∫ x, max (-e x) 0 ∂μ) := by
  have hn := integral_mono_measure hle
    (ae_of_all μ (fun x => le_max_right (-e x) 0)) he.neg_part
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
  rw [← integral_neg,← integral_const_mul]
  refine integral_mono_ae hf.neg ((he.neg_part.mono_measure hle).const_mul _) ?_
  filter_upwards [hκ] with x hx
  change -(4*κ x*e x) ≤ 4*K * max (-e x) 0
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (mul_nonneg (by norm_num) hx.1)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
      (le_max_right _ _))

end
end Paper
