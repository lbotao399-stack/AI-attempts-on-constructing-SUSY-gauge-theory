import StressReadings.Cells

/-! A one-variable identity principle on the affine sections of the tube. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
open Complex

abbrev Config (k : ℕ) := Fin k → Fin 4 → ℂ

/-- Propagate equality from a short real interval to a complex endpoint. -/
theorem ray_zero {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k)) {p v : Config k}
    (hp : p ∈ tube k) {b : ℂ} (hb : p + b • v ∈ tube k)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, F (p + (t : ℂ) • v) = 0) :
    F (p + b • v) = 0 := by
  let L : ℂ → Config k := fun w => p + w • v
  let U := L ⁻¹' tube k
  have ld : Differentiable ℂ L := (differentiable_const _).add (differentiable_id.smul_const v)
  have ho : IsOpen U := tube_open.preimage ld.continuous
  have cv : Convex ℝ U := by
    intro x hx y hy a c ha hc hac
    change L _ ∈ tube k
    have eq : L (a • x + c • y) = a • L x + c • L y := by
      have e : a • p + c • p = p := by rw [← add_smul, hac, one_smul]
      simp only [L, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm (a • p), e]
    rw [eq]
    exact tube_convex hx hy ha hc hac
  have an : DifferentiableOn ℂ (F ∘ L) U := hf.comp ld.differentiableOn fun _ h => h
  have h0 : (0 : ℂ) ∈ U := by simpa only [U, mem_preimage, L, zero_smul, add_zero] using hp
  have seq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · exact (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).ne' (Complex.ofReal_eq_zero.mp h)
  have hits : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (F ∘ L) w = 0 :=
    seq.frequently (tendsto_one_div_add_atTop_nhds_zero_nat.eventually hz).frequently
  exact (an.analyticOnNhd ho).eqOn_zero_of_preconnected_of_frequently_eq_zero
    cv.isPreconnected h0 hits (show b ∈ U from hb)

theorem euclid_line (x y : Points k) (t : ℝ) :
    euclid (x + t • y) = euclid x + (t : ℂ) • euclid y := by
  funext j μ
  by_cases e : μ = 0
  · simp [euclid,e]; ring
  · simp [euclid,e]

theorem extend_cells {F : Kernel k} (hf : DifferentiableOn ℂ F (tube k))
    (hz : ∀ x ∈ cells k, F (euclid x) = 0) (y : Points k) (hy : euclid y ∈ tube k) :
    F (euclid y) = 0 := by
  have h : euclid (anchor k) + (1 : ℂ) • euclid (y - anchor k) = euclid y := by
    simpa using (euclid_line (anchor k) (y - anchor k) 1).symm
  rw [← h]
  refine ray_zero hf (cells_tube (anchor_mem k)) (h.symm ▸ hy) ?_
  have c : Continuous (fun t : ℝ => anchor k + t • (y - anchor k)) := by fun_prop
  have p := c.continuousAt (x := 0) |>.eventually
    (show cells k ∈ 𝓝 (anchor k + (0 : ℝ) • (y - anchor k)) from
      Metric.isOpen_ball.mem_nhds (by simp))
  filter_upwards [p] with t ht
  rw [← euclid_line]
  exact hz _ ht

#print axioms StressReadings.Config
#print axioms StressReadings.ray_zero
#print axioms StressReadings.euclid_line
#print axioms StressReadings.extend_cells

end StressReadings
