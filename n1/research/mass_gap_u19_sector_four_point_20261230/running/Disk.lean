import SectorFourth.Word

/-! Two-dimensional marginal of a radial probability bump. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

abbrev Plane := ℝ × ℝ

def transform (μ : Measure Plane) (a b : ℂ) : ℂ :=
  ∫ x, exp (a * (x.1 : ℂ) + b * (x.2 : ℂ)) ∂μ

structure Disk (r : ℝ) where
  μ : Measure Plane
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0:Plane) r
  mean : (∫ x, x.1 ∂μ) = 0
  rotation : ∀ m θ : ℝ,
    transform μ (m * cos θ) (m * sin θ) = transform μ m 0

attribute [instance] Disk.prob

theorem Disk.int (b : Disk r) {E : Type} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f b.μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) r).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (b.support.mono hC)

theorem Disk.axis (b : Disk r) (m : ℝ) (hm : 0 ≤ m) :
    1 ≤ ‖transform b.μ m 0‖ ∧ ‖transform b.μ m 0‖ ≤ Real.exp (r * m) := by
  have he : transform b.μ m 0 = (↑(∫ x, Real.exp (m * x.1) ∂b.μ) : ℂ) := by
    simp only [transform,zero_mul,add_zero,integral_complex_ofReal,← ofReal_mul,
      ← ofReal_exp]
  have hi : Integrable (fun x : Plane => Real.exp (m * x.1)) b.μ := b.int (by fun_prop)
  have hp : 0 ≤ ∫ x, Real.exp (m * x.1) ∂b.μ := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [he,norm_real,Real.norm_of_nonneg hp]
  constructor
  · have hx : Integrable (fun x : Plane => m * x.1) b.μ := b.int (by fun_prop)
    have hl := integral_mono (hx.add (integrable_const (1:ℝ))) hi
      (fun _ => Real.add_one_le_exp _)
    simpa [integral_add hx (integrable_const _),integral_const_mul,b.mean] using hl
  · have hu := integral_mono_ae hi (integrable_const (Real.exp (r * m))) (by
      filter_upwards [b.support] with x hx
      have hl : x.1 ≤ r := (le_abs_self _).trans ((norm_fst_le x).trans (by simpa using hx))
      exact Real.exp_le_exp.mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hl hm))
    simpa using hu

#print axioms SectorRunning.Plane
#print axioms SectorRunning.transform
#print axioms SectorRunning.Disk
#print axioms SectorRunning.Disk.int
#print axioms SectorRunning.Disk.axis

end SectorRunning
end
