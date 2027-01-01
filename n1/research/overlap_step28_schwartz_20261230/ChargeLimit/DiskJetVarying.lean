import ChargeLimit.DiskJetSecant

/-! Replacement of the true massless secant at varying periods and velocities. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Massless

open ComplexLink (Domain family)
open DiskJet (Region logarithm coefficient Second)
open Thermal.Vacuum (logPf curvature)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {t : ℝ} {z : ℂ}

open ChargeLimit.Chart.Coordinates (total_nonneg)
open ComplexLink (length_sq)

theorem varying {ι : Type*} {l : Filter ι} {R : ℝ}
    {u : ι → ℝ} {n : ι → ℕ+} {A : (i : ι) → Tree.Links (n i)}
    (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ i in l, u i ≠ 0)
    (ha : ∀ᶠ i in l, Forest.mass (A i) ≤ R) :
    Tendsto (fun i => Thermal.Vacuum.secant (Tree.lift (A i)) (u i) -
      curvature (opposite (n i)) (Tree.lift (A i))) l (𝓝 0) := by
  obtain ⟨δ,C,hd,hc,h⟩ := rate
  have he := ((hu.abs.mul_const (Real.sqrt R)).const_mul C).mul_const R
  simp only [mul_zero,abs_zero,zero_mul] at he
  have hh := (hu.pow 2).mul_const R
  rw [zero_pow (by decide),zero_mul] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hn,ha,hh.eventually (gt_mem_nhds hd)] with i hn' ha' hr
  have hx : ComplexLink.length (A i) ≤ Real.sqrt R := Real.sqrt_le_sqrt ha'
  rw [Real.norm_eq_abs]
  apply (h (A i) _ hn' ((mul_le_mul_of_nonneg_left ha' (sq_nonneg _)).trans_lt hr)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hc.le) ha' (total_nonneg _) (by positivity)

end ChargeLimit.Massless
