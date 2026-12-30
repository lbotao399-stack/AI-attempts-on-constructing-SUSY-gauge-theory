import XuGap.OddBand
import XuGap.SpatialBox

/-!
# Xu C.2. A spatial plateau for a single joint vector measure

Only the translation identity with a spectral projection on
the bra and the diagonal norm formula enter the calculation.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure SpatialSpectrum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : Spatial → H →L[ℂ] H
  cont : ∀ v, Continuous fun x => U x v
  iso : ∀ x v, ‖U x v‖ = ‖v‖
  μ : H → Measure (ℝ × Spatial)
  finite : ∀ v, IsFiniteMeasure (μ v)
  P : Set (ℝ × Spatial) → H →L[ℂ] H
  mass : ∀ S, MeasurableSet S → ∀ v, (μ v).real S = ‖P S v‖^2
  wave : ∀ S, MeasurableSet S → ∀ v x, ⟪P S v,U x v⟫_ℂ =
    ∫ p in S, spatialPhase p.2 x ∂μ v

theorem spatial_phase_prod {μ : Measure (ℝ × Spatial)} [IsFiniteMeasure μ]
    {g : Spatial → ℂ} (hc : Continuous g) (hg : Integrable g) :
    Integrable (fun z : Spatial × (ℝ × Spatial) => g z.1 * spatialPhase z.2.2 z.1)
      (volume.prod μ) := by
  have h : Continuous (fun z : Spatial × (ℝ × Spatial) => g z.1 * spatialPhase z.2.2 z.1) := by
    unfold spatialPhase
    fun_prop
  refine (hg.norm.mul_prod (integrable_const (μ := μ) (1:ℝ))).mono' h.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [norm_mul,spatialPhase_norm,le_refl]

variable (T : SpatialSpectrum H) [CompleteSpace H]
  {S : Set (ℝ × Spatial)} {b : Fin 3 → ℝ} {q : Spatial}

theorem SpatialSpectrum.plateau (hS : MeasurableSet S) (hb : ∀ i, 0 < b i)
    (h : ∀ p ∈ S, ∀ i, |p.2 i - q i| ≤ b i) (v : H) :
    ⟪T.P S v,∫ x, boxKernel spatialKernel b q x • T.U x v⟫_ℂ =
      (↑((T.μ v).real S) : ℂ) := by
  letI := T.finite v
  let g := boxKernel spatialKernel b q
  have hg : Integrable g := (boxKernel_integrable spatialKernel hb q).1
  have hc : Continuous g := boxKernel_cont _ _ _
  have hi : Integrable fun x => g x • T.U x v :=
    spatial_smear_integrable hg (T.cont v) (M := ‖v‖) fun x => (T.iso x v).le
  rw [← integral_inner hi]
  simp_rw [inner_smul_right, T.wave S hS, ← integral_const_mul]
  have hp := spatial_phase_prod (μ := (T.μ v).restrict S) hc hg
  rw [integral_integral_swap hp]
  have e (p : ℝ × Spatial) (hs : p ∈ S) : (∫ x, g x * spatialPhase p.2 x) = 1 := by
    unfold g
    rw [boxKernel_phase hb,boxFrequency_plateau hb (h p hs)]
  rw [setIntegral_congr_fun hS (g := fun _ => (1:ℂ)) e,setIntegral_const]
  simp

theorem SpatialSpectrum.box (hS : MeasurableSet S) (hb : ∀ i, 0 < b i)
    (h : ∀ p ∈ S, ∀ i, |p.2 i - q i| ≤ b i) (v : H) :
    ‖T.P S v‖ ≤ ‖∫ x, boxKernel spatialKernel b q x • T.U x v‖ := by
  have u := norm_inner_le_norm (T.P S v) (∫ x, boxKernel spatialKernel b q x • T.U x v)
    (𝕜 := ℂ)
  rw [T.plateau hS hb h,Complex.norm_real,T.mass S hS,Real.norm_of_nonneg (sq_nonneg _),sq] at u
  rcases (norm_nonneg (T.P S v)).eq_or_lt with hx | hx
  · rw [← hx]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left u hx

end XuGap
