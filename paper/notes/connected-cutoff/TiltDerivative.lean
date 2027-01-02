import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Response to a bounded continuous real perturbation of a finite integral

The amplitude itself only needs to be integrable. The derivative bound
used under the integral is local in the interpolation parameter and can
depend on the volume. It never enters the final response estimate.
-/
namespace Paper.Reflection
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (S : X → ℝ) (f : X → E)

def tiltedIntegral (t : ℝ) : E := ∫ x, Real.exp (t*S x) • f x ∂μ

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem tiltedIntegral_zero : tiltedIntegral μ S f 0 = ∫ x, f x ∂μ := by
  simp [tiltedIntegral]

variable {μ S f} (hs : Continuous S) (hf : Integrable f μ)
include hs hf

theorem continuous_mul_integrable : Integrable (fun x => S x • f x) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  exact hf.bdd_smul C hs.aestronglyMeasurable (ae_of_all μ fun x => hC x (Set.mem_univ _))

theorem tilted_integrable (t : ℝ) : Integrable (fun x => Real.exp (t*S x) • f x) μ :=
  continuous_mul_integrable (continuous_const.mul hs).rexp hf

theorem tiltedIntegral_deriv (t : ℝ) :
    HasDerivAt (tiltedIntegral μ S f) (tiltedIntegral μ S (fun x => S x • f x) t) t := by
  let J := Set.Icc (t-1) (t+1)
  have hj : J ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hd : Continuous (fun p : ℝ × X => Real.exp (p.1 * S p.2) * S p.2) :=
    (continuous_fst.mul (hs.comp continuous_snd)).rexp.mul (hs.comp continuous_snd)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_univ (X:=X)) :
    IsCompact (J ×ˢ Set.univ)).exists_bound_of_continuousOn hd.continuousOn
  have hf' := continuous_mul_integrable hs hf
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun s x => Real.exp (s * S x) • f x)
    (F':=fun s x => Real.exp (s * S x) • (S x • f x))
    (bound:=fun x => C * ‖f x‖) hj
    (Eventually.of_forall fun s => (tilted_integrable hs hf s).aestronglyMeasurable)
    (tilted_integrable hs hf t) (tilted_integrable hs hf' t).aestronglyMeasurable
    (ae_of_all μ fun x s hsj => by
      rw [← mul_smul,norm_smul]
      exact mul_le_mul_of_nonneg_right (hC (s,x) ⟨hsj,Set.mem_univ _⟩) (norm_nonneg _))
    (hf.norm.const_mul C)
    (ae_of_all μ fun x s _ => by
      simpa only [one_mul,mul_smul] using
        (((hasDerivAt_id' s).mul_const (S x)).exp.smul_const (f x)))
  exact h.2

theorem tiltedIntegral_continuous : Continuous (tiltedIntegral μ S f) :=
  continuous_iff_continuousAt.mpr fun t => (tiltedIntegral_deriv hs hf t).continuousAt

theorem tiltedIntegral_sum_deriv {ι : Type*} (s : Finset ι) (A : ι → X → ℝ)
    (ha : ∀ i, Continuous (A i)) (he : ∀ x, S x = ∑ i ∈ s, A i x) (t : ℝ) :
    HasDerivAt (tiltedIntegral μ S f)
      (∑ i ∈ s, tiltedIntegral μ S (fun x => A i x • f x) t) t := by
  have eq : tiltedIntegral μ S (fun x => S x • f x) t =
      ∑ i ∈ s, tiltedIntegral μ S (fun x => A i x • f x) t := by
    unfold tiltedIntegral
    rw [← integral_finsetSum s (fun i _ =>
      tilted_integrable hs (continuous_mul_integrable (ha i) hf) t)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.smul_sum,← Finset.sum_smul,← he]
  rw [← eq]
  exact tiltedIntegral_deriv hs hf t

end
end Paper.Reflection
