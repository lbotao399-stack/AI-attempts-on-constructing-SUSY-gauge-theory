import TargetReconstruction.Rotation.PolyHol

/-! # An inverse moment from integrability on the time axis -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

open Set

def moment (q : Space) := Real.exp (-(q 3)/2) / q 3

def Fall (f : Space → ℂ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ‖f (r • axis 3)‖ ≤ C / r^4

lemma moment_int {m : Measure Space} [IsFiniteMeasure m] {f : Space → ℂ} (hm : Spec f m)
    (h : Fall f) : (∀ᵐ q ∂m, 0 < q 3) ∧ Integrable moment m := by
  obtain ⟨C,hC,hf⟩ := h
  let μ : Measure ℝ := volume.restrict (Ioi (1/2))
  let g (x : ℝ × Space) := Real.exp (-(x.2 3) * x.1)
  have ae : ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr hm.1
  have ax : ∀ᵐ t ∂μ, 1/2 < t := ae_restrict_mem measurableSet_Ioi
  have cont : Continuous g := by unfold g; fun_prop
  have gi : Integrable g (μ.prod m) := by
    apply (integrable_prod_iff cont.aestronglyMeasurable).mpr
    constructor
    · refine ax.mono fun t ht => (integrable_const (1:ℝ)).mono'
        (cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      refine ae.mono fun q hq => ?_
      simp only [g,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.1) (by linarith)
    have ha := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1)
      (by norm_num : (0:ℝ) < 1/2)).integrable.const_mul C
    apply ha.mono' (cont.norm.aestronglyMeasurable.integral_prod_right' (ν:=m))
    refine ax.mono fun t ht => ?_
    have ht0 : 0 < t := by linarith
    have k := hm.2 ((t+1/2) • axis 3) (by simp; linarith)
    have hw (q : Space) : weight 3 (((t+1/2) • axis 3) 3 - 1/2) ((t+1/2) • axis 3) q =
        (g (t,q) : ℂ) := by
      have a : sp ((t+1/2) • axis 3) = 0 := by
        ext i
        fin_cases i <;> simp [sp]
      rw [weight,sum_sp,a,inner_zero_left]
      simp [g,mul_comm]
    simp_rw [hw] at k
    rw [integral_complex_ofReal] at k
    have b := hf (t+1/2) (by linarith)
    rw [k,norm_real] at b
    simp only [g,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, show t ^ (4:ℝ) = t ^ (4:ℕ) by norm_cast]
    exact b.trans (div_le_div_of_nonneg_left hC (by positivity) (by gcongr; linarith))
  have pos : ∀ᵐ q ∂m, 0 < q 3 := by
    filter_upwards [ae,gi.prod_left_ae] with q hq hi
    refine lt_of_le_of_ne hq.1 fun he => ?_
    have bad : IntegrableOn (fun _ => (1:ℝ)) (Ioi (1/2:ℝ)) volume := by
      simpa [g,← he,μ,IntegrableOn] using hi
    simp [integrableOn_const_iff] at bad
  refine ⟨pos,gi.integral_prod_right.congr ?_⟩
  filter_upwards [pos] with q hq
  change (∫ t in Ioi (1/2:ℝ), Real.exp (-(q 3) * t)) = moment q
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hq),moment,neg_div_neg_eq, mul_one_div]

