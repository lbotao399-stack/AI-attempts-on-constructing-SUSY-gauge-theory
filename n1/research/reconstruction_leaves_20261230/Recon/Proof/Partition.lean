import LatticeDag.Split.Partition
import LatticeDag.PeriodicAlgebra

/-!
# The partition functions are entire in the bare coupling

The product of the plaquette weights is `exp (β s) c` with a real continuous `s`, so both partition functions are
integrals `∫ exp (β s) G` over a compact space. Such an integral is entire in `β`, whether `G` is integrable or not.
-/

noncomputable section
open MeasureTheory LatticeGap LatticeDag LatticeDag.Energy LatticeDag.BoundsSplit XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01

namespace Recon.Partition

section General
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ} {S : ℝ} {G : X → ℂ}

theorem exp_meas (hs : Measurable s) (β : ℂ) : Measurable fun x => Complex.exp (β * s x) :=
  Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hs))

omit [MeasurableSpace X] in
theorem exp_bound (hS : ∀ x, |s x| ≤ S) (β : ℂ) (x : X) : ‖Complex.exp (β * s x)‖ ≤ Real.exp (‖β‖ * S) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hS x) (norm_nonneg _)

theorem exp_integrable (hs : Measurable s) (hS : ∀ x, |s x| ≤ S) (hG : Integrable G μ) (β : ℂ) :
    Integrable (fun x => Complex.exp (β * s x) * G x) μ :=
  hG.bdd_mul' (exp_meas hs β).aestronglyMeasurable (Filter.Eventually.of_forall (exp_bound hS β))

/-- The factor `exp (β s)` is bounded with a bounded inverse, so it does not change integrability. -/
theorem integrable_of_exp (hs : Measurable s) (hS : ∀ x, |s x| ≤ S) (β : ℂ)
    (h : Integrable (fun x => Complex.exp (β * s x) * G x) μ) : Integrable G μ := by
  refine (exp_integrable hs hS h (-β)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [← mul_assoc, ← Complex.exp_add]
  simp

/-- `∫ exp (β s) G` is entire in `β` for a bounded measurable real `s` and any function `G`. -/
theorem entire (hs : Measurable s) (hS : ∀ x, |s x| ≤ S) (G : X → ℂ) :
    Differentiable ℂ fun β : ℂ => ∫ x, Complex.exp (β * s x) * G x ∂μ := by
  by_cases hG : Integrable G μ
  · intro β
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun β x => Complex.exp (β * s x) * s x * G x)
      (bound := fun x => Real.exp ((‖β‖ + 1) * S) * S * ‖G x‖) one_pos
      (Filter.Eventually.of_forall fun b => (exp_integrable hs hS hG b).aestronglyMeasurable) (exp_integrable hs hS hG β)
      (((exp_meas hs β).mul (Complex.measurable_ofReal.comp hs)).aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x b hb => ?_) (hG.norm.const_mul _)
      (Filter.Eventually.of_forall fun x b _ => ?_)).2.differentiableAt
    · have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x)
      have hb' : ‖b‖ ≤ ‖β‖ + 1 := by
        have h1 := norm_le_norm_add_norm_sub' b β
        have h2 : ‖b - β‖ < 1 := by simpa [dist_eq_norm] using hb
        linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ((exp_bound hS b x).trans ?_) (hS x) (abs_nonneg _) (Real.exp_pos _).le)
        (norm_nonneg _)
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb' hS0)
    · have h := (((hasDerivAt_id b).mul_const (s x : ℂ)).cexp).mul_const (G x)
      simpa using h
  · have h : (fun β : ℂ => ∫ x, Complex.exp (β * s x) * G x ∂μ) = fun _ => 0 :=
      funext fun β => integral_undef fun h => hG (integrable_of_exp hs hS β h)
    rw [h]
    exact differentiable_const _

end General

variable {n : ℕ}

/-- Half the sum of the traces of the plaquettes `p x μ ν` with `μ < ν`. -/
def action (p : Site n → Fin 4 → Fin 4 → Mat2) : ℝ := ∑ x, ∑ μ, ∑ ν, if μ < ν then traceReal (p x μ ν) / 2 else 0

/-- The product of the weights is an exponential, linear in `β`, times the product of the collars. -/
theorem prod_weight (β : ℂ) (p : Site n → Fin 4 → Fin 4 → Mat2) :
    (∏ x, ∏ μ, ∏ ν, if μ < ν then weightC β (p x μ ν) else 1) =
      Complex.exp (β * action p) * ∏ x, ∏ μ, ∏ ν, if μ < ν then (collar (p x μ ν) : ℂ) else 1 := by
  unfold action
  push_cast
  simp only [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  split_ifs
  · rw [weightC]; congr 2; push_cast; ring
  · simp

/-- An integral over the links whose plaquettes are continuous functions of the links is entire in `β`. -/
theorem entire_links (p : Config n → Site n → Fin 4 → Fin 4 → Mat2) (hp : ∀ x μ ν, Continuous fun U => p U x μ ν) (G : Config n → ℂ) :
    Differentiable ℂ fun β : ℂ =>
      ∫ U, (∏ x, ∏ μ, ∏ ν, if μ < ν then weightC β (p U x μ ν) else 1) * G U ∂linkMeasure n := by
  have hc : Continuous fun U => action (p U) := by
    unfold action
    refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ => continuous_finset_sum _ fun ν _ => ?_
    split_ifs
    · exact (traceReal_continuous.comp (hp x μ ν)).div_const 2
    · exact continuous_const
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have h := entire (μ := linkMeasure n) hc.measurable (fun U => hS U (Set.mem_univ U))
    fun U => (∏ x, ∏ μ, ∏ ν, if μ < ν then (collar (p U x μ ν) : ℂ) else 1) * G U
  simpa only [prod_weight, mul_assoc] using h

end Recon.Partition

/-- **The partition functions of A and P are entire in the bare coupling.** -/
theorem Recon.partitionHolomorphic : LatticeDag.Energy.PartitionHolomorphic := fun _ _ =>
  ⟨Recon.Partition.entire_links _ (fun x μ ν => plaquette_continuous x μ ν) _,
    Recon.Partition.entire_links _ (fun x μ ν => (plaquette_continuous (Magnetic.embed x) μ ν).comp LatticeDag.Periodic.lift_continuous) _⟩

example : LatticeDag.Energy.PartitionHolomorphic := Recon.partitionHolomorphic
#print axioms Recon.partitionHolomorphic
