import ChargeLimit.DiskJetSecond

/-! Convergent expansion, Hessian bound, and uniform cubic estimate for the real massless logarithm. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Massless

open ComplexLink (Domain family)
open DiskJet (Region logarithm coefficient Second)
open Thermal.Vacuum (logPf curvature)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {t : ℝ} {z : ℂ}

theorem Chart.series (T : Chart) (cut : Lattice N) (h : ComplexLink.length A * |t| < T.radius/2) :
    HasSum (fun n : ℕ => (t:ℂ)^n * coefficient (value cut A) n)
      (↑(increment cut A t) : ℂ) := by
  rw [← real_value T.domain cut (h.trans_le ((half_le_self T.pos.le).trans T.le))]
  exact (T.bounded cut A).series (by rwa [Complex.norm_real,Real.norm_eq_abs])

theorem Chart.coefficients (T : Chart) (cut : Lattice N) (A : Tree.Links N) (n : ℕ) :
    ‖coefficient (value cut A) n‖ ≤ ((2/T.radius) * ComplexLink.length A)^n := by
  simpa using (T.bounded cut A).coefficient_norm n

theorem Chart.curvature_bound (T : Chart) (cut : Lattice N) (A : Tree.Links N) :
    |curvature cut (Tree.lift A)| ≤ (2/T.radius)^2 * Forest.mass A := by
  have he := T.coefficients cut A 2
  rwa [(leading cut A).2.2,Complex.norm_real,Real.norm_eq_abs,mul_pow,ComplexLink.length_sq] at he

theorem Chart.cubic (T : Chart) (cut : Lattice N) (h : ComplexLink.length A * |t| < T.radius) :
    |increment cut A t - t^2 * curvature cut (Tree.lift A)| ≤
      (2/T.radius)^3 * (ComplexLink.length A * |t|)^3 := by
  have hz : ComplexLink.length A * ‖(t:ℂ)‖ < T.radius := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he := ((T.bounded cut A).cubic (zero cut A) (second cut A) hz).2
  rwa [real_value T.domain cut (h.trans_le T.le),← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at he

end ChargeLimit.Massless
