import Mathlib

/-! Real second moments and simultaneous almost sure convergence.
Only finitely many entries are coupled at the selection step. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace PhysicalSector

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}

theorem variance [IsProbabilityMeasure μ] {f g : Λ → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (bound : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ (g x).re) (c : ℂ) :
    Integrable (fun x => ‖f x - c‖^2) μ ∧
      (∫ x, ‖f x - c‖^2 ∂μ) ≤
        (∫ x, g x ∂μ).re + ‖c‖^2 - 2 * ((∫ x, f x ∂μ) * conj c).re := by
  let a (x : Λ) := (g x).re + ‖c‖^2 - 2 * (f x * conj c).re
  have ha : Integrable a μ :=
    (hg.re.add (integrable_const _)).sub ((hf.mul_const (conj c)).re.const_mul _)
  have maj : ∀ᵐ x ∂μ, ‖f x - c‖^2 ≤ a x := by
    filter_upwards [bound] with x hx
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
    exact sub_le_sub (add_le_add hx le_rfl) le_rfl
  have hi : Integrable (fun x => ‖f x - c‖^2) μ := by
    refine ha.mono' ((hf.sub (integrable_const _)).aestronglyMeasurable.norm.pow 2) ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using maj
  refine ⟨hi, (integral_mono_ae hi ha maj).trans_eq ?_⟩
  have r (u : Λ → ℂ) (hu : Integrable u μ) :
      (∫ x, (u x).re ∂μ) = (∫ x, u x ∂μ).re := integral_re hu
  have r1 : Integrable (fun x => (g x).re) μ := hg.re
  have r2 : Integrable (fun x => (g x).re + ‖c‖^2) μ := r1.add (integrable_const _)
  have r3 : Integrable (fun x => 2 * (f x * conj c).re) μ :=
    (hf.mul_const (conj c)).re.const_mul _
  unfold a
  rw [integral_sub r2 r3, integral_add r1 (integrable_const _), r g hg, integral_const,
    integral_const_mul, r (fun x => f x * conj c) (hf.mul_const _), integral_mul_const,
    measureReal_univ_eq_one, one_smul]

/-- A common subsequence even if the sector probability space is not countably generated. -/
theorem simultaneous {ι : Type} [Fintype ι] (F : ℕ → ι → Λ → ℂ) (z : ι → ℂ)
    (hi : ∀ n i, Integrable (fun x => ‖F n i x - z i‖^2) μ)
    (ht : ∀ i, Tendsto (fun n => ∫ x, ‖F n i x - z i‖^2 ∂μ) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => F (r n) i x) atTop (𝓝 (z i)) := by
  let u (n : ℕ) (x : Λ) := ∑ i, ‖F n i x - z i‖^2
  have nn (n x) : 0 ≤ u n x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have I (n) : Integrable (u n) μ := integrable_finset_sum _ fun i _ => hi n i
  have t : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_finset_sum Finset.univ fun i _ => ht i
    simp only [Finset.sum_const_zero] at h
    exact h.congr fun n => (integral_finset_sum _ fun i _ => hi n i).symm
  let U (n) : Λ →₁[μ] ℝ := (I n).toL1
  have hU : Tendsto U atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (t.congr fun n => ?_)
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(I n).coeFn_toL1] with x hx
    change u n x = ‖U n x‖
    change U n x = u n x at hx
    rw [hx, Real.norm_of_nonneg (nn n x)]
  obtain ⟨r, hr, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  have all : ∀ᵐ x ∂μ, ∀ n, U n x = u n x := ae_all_iff.mpr fun n => (I n).coeFn_toL1
  refine ⟨r, hr, ?_⟩
  filter_upwards [all, hae, Lp.coeFn_zero ℝ 1 μ] with x hx h h0
  simp only [hx, h0, Pi.zero_apply] at h
  intro i
  have small : Tendsto (fun n => ‖F (r n) i x - z i‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      Finset.single_le_sum (f := fun j => ‖F (r n) j x - z j‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _)] using small.sqrt

#print axioms PhysicalSector.variance
#print axioms PhysicalSector.simultaneous
end PhysicalSector
