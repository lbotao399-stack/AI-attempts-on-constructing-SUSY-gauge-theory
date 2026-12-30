import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic

/-!
# Deterministic extraction for finitely many square errors

Any prescribed sampling with summable upper bounds works. The result
is summability of the squared errors on one full-measure set.
-/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace SectorGap.Point

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}

theorem loss [IsProbabilityMeasure μ] (c : ℂ) {U : Λ → ℂ} {R : Λ → ℝ}
    (a : Integrable U μ) (b : Integrable R μ) (k : ∀ᵐ x ∂μ, ‖U x‖^2 ≤ R x) :
    Integrable (fun x => ‖c-U x‖^2) μ ∧
      (∫ x, ‖c-U x‖^2 ∂μ) ≤ ‖c‖^2 - 2 * ⟪c,∫ x, U x ∂μ⟫_ℝ + ∫ x, R x ∂μ := by
  have m := a.aestronglyMeasurable.norm
  have v : Integrable (fun x => ‖U x‖^2) μ := by
    refine b.mono' (by simpa only [sq] using m.mul m) ?_
    filter_upwards [k] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg (‖U x‖ : ℝ))]
  have u : Integrable (fun x => ⟪c,U x⟫_ℝ) μ := a.const_inner c
  have hc : (∫ _ : Λ, ‖c‖^2 ∂μ) = ‖c‖^2 := by simp [integral_const,measureReal_def]
  simp_rw [norm_sub_sq_real]
  refine ⟨((integrable_const _).sub (u.const_mul _)).add v,?_⟩
  rw [integral_add ((integrable_const (‖c‖^2)).sub' (u.const_mul (2:ℝ))) v,
    integral_sub (integrable_const (‖c‖^2)) (u.const_mul (2:ℝ)),hc,integral_const_mul,
    integral_inner a]
  exact add_le_add le_rfl (integral_mono_ae v b k)

/-- The nonnegative case of the summability argument in
Mathlib's proof of MeasureTheory.integral_tsum. -/
theorem summable_ae {U : ℕ → Λ → ℝ} (n : ∀ j x, 0 ≤ U j x)
    (i : ∀ j, Integrable (U j) μ) (a : Summable fun j => ∫ x, U j x ∂μ) :
    ∀ᵐ x ∂μ, Summable fun j => U j x := by
  have u j : AEMeasurable (fun x => ‖U j x‖ₑ) μ :=
    (i j).aestronglyMeasurable.enorm
  have e (j : ℕ) : (∫⁻ x, ‖U j x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, U j x ∂μ) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (i j)]
    simp_rw [Real.norm_of_nonneg (n j _)]
  have k : (∫⁻ x, ∑' j, ‖U j x‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum u,funext e,← ENNReal.ofReal_tsum_of_nonneg
      (fun j => integral_nonneg (n j)) a]
    exact ENNReal.ofReal_ne_top
  refine (ae_lt_top' (AEMeasurable.ennreal_tsum u) k).mono ?_
  intro x hx
  have g : Summable (fun j => (‖U j x‖₊ : ℝ)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  simpa only [coe_nnnorm,Real.norm_of_nonneg (n _ x)] using g

variable {I : Type*} [Fintype I] {Y : I → ℕ → Λ → ℂ} {c : I → ℂ}
    {cost : ℕ → I → ℝ} {budget : ℕ → ℝ}

theorem schedule (bound : ∀ q, ∑ i, cost q i ≤ budget q)
    (h : ∀ i q, Integrable (fun a => ‖c i - Y i q a‖^2) μ ∧
      (∫ a, ‖c i - Y i q a‖^2 ∂μ) ≤ cost q i)
    (f : ℕ → ℕ) (s : Summable (fun n => budget (f n))) :
    ∀ᵐ a ∂μ, ∀ i, Summable (fun n => ‖c i - Y i (f n) a‖^2) := by
  classical
  refine ae_all_iff.mpr fun i => ?_
  have d (q : ℕ) (j : I) : 0 ≤ cost q j :=
    (integral_nonneg fun _ => sq_nonneg _).trans (h j q).2
  refine summable_ae (U := fun n a => ‖c i - Y i (f n) a‖^2)
    (fun _ _ => sq_nonneg _) (fun _ => (h _ _).1) ?_
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ s
  intro n
  exact (h _ _).2.trans ((Finset.single_le_sum (f := cost (f n))
    (fun j _ => d _ j) (Finset.mem_univ i)).trans (bound _))

theorem value_of_summable {v : ℕ → ℂ} {z : ℂ} (h : Summable fun n => ‖z - v n‖^2) :
    Tendsto v atTop (𝓝 z) := by
  have e : Tendsto (fun n => z - v n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)]
      using (Real.continuous_sqrt.tendsto 0).comp h.tendsto_atTop_zero
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x := z)).sub e

end SectorGap.Point

#print axioms SectorGap.Point.loss
#print axioms SectorGap.Point.summable_ae
#print axioms SectorGap.Point.schedule
#print axioms SectorGap.Point.value_of_summable
