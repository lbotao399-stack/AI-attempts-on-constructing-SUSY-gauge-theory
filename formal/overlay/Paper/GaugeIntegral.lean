import Paper.Gaussian
import Paper.GaugeEnergy

/-! # The bosonic factor of Step 7, with its dimension and sign -/

namespace Paper.Gaussian
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} (b : ℕ) (U : GaugeField N)

lemma symmetric : (gaugeForm b U)ᵀ=gaugeForm b U := by
  ext p q
  simp only [gaugeForm,transpose_apply,of_apply]
  rw [add_comm (Pi.single q 1) (Pi.single p 1),sub_right_comm]

lemma energy (x : LinkField N) :
    gaugeEnergy b U x = x ⬝ᵥ ((gaugeForm b U).map Complex.re) *ᵥ x := by
  have e : gaugeEnergy b U 0=0 := by
    obtain ⟨B,h⟩ := energy_quadratic b U
    rw [h,map_zero]
  rw [← real_part,gaugeForm_energy]
  simp only [Complex.ofReal_re,Complex.ofReal_im]
  exact (add_zero _).symm.trans (congrArg (_ + ·) e.symm)

/-- The Lebesgue measure is the product over all real link coordinates.
For a determinant density w, the exponent is the sum of -Re(w)/2. -/
theorem gauge {S : Set (GaugeField N)} {c C r : ℝ} (hc : 0<c)
    (a : Controlled S (gaugeForm b) c C r) :
    ∃ w : GaugeField N → Lattice N → ℝ,
    (∀ U ∈ S, Integrable (fun A => Real.exp (-gaugeEnergy b U A/2)) ∧
      (∫ A, Real.exp (-gaugeEnergy b U A/2)) =
        Real.sqrt (2*Real.pi)^Fintype.card (Lattice N × Fin 4 × Fin 3) * Real.exp (∑ x, w U x)) ∧
    (∀ U ∈ S, ∀ x, ‖w U x‖ ≤ C/2) ∧
    ∀ U ∈ S, ∀ V ∈ S, ∀ x R, AgreeNear x R U V → ‖w U x-w V x‖ ≤ C/2*r^R := by
  obtain ⟨z,detz,bound,locality⟩ := a.determinant
  refine ⟨fun U x => -((z U x).re/2),fun U hU => ?_,fun U hU x => ?_,fun U hU V hV x R h => ?_⟩
  · have e := evaluate (symmetric b U) (fun i j => Complex.ofReal_im _) hc (a.gap U hU) (detz U hU)
    simp_rw [energy,Finset.sum_neg_distrib,← Finset.sum_div,← Complex.re_sum]
    exact e
  · rw [norm_neg,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (bound U hU x)) (by norm_num)
  · rw [neg_sub_neg,norm_sub_rev,← sub_div,← Complex.sub_re,Real.norm_eq_abs,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (locality U hU V hV x R h)) (by norm_num)
end
end Paper.Gaussian
