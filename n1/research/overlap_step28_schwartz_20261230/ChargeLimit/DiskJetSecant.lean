import ChargeLimit.DiskJetUniform

/-! Secants at changing periods with a uniform rate and no support hypothesis. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Massless

open ComplexLink (Domain family)
open DiskJet (Region logarithm coefficient Second)
open Thermal.Vacuum (logPf curvature)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {t : ℝ} {z : ℂ}

theorem Chart.secant (T : Chart) (cut : Lattice N) (ht : t ≠ 0)
    (h : t^2 * Forest.mass A < T.radius^2) :
    |increment cut A t / t^2 - curvature cut (Tree.lift A)| ≤
      (2/T.radius)^3 * (|t| * ComplexLink.length A) * Forest.mass A := by
  have hh : ComplexLink.length A * |t| < T.radius := by
    apply lt_of_pow_lt_pow_left₀ 2 T.pos.le
    rwa [mul_pow,sq_abs,ComplexLink.length_sq,mul_comm]
  rw [div_sub' (pow_ne_zero 2 ht),abs_div,abs_of_pos (sq_pos_of_ne_zero ht)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr
  refine (T.cubic cut hh).trans_eq ?_
  rw [← ComplexLink.length_sq]
  calc
    _ = (2/T.radius)^3 * (|t| * ComplexLink.length A) * ComplexLink.length A ^ 2 * |t|^2 := by ring
    _ = _ := by rw [sq_abs]

theorem rate :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ),
      t ≠ 0 → t^2 * Forest.mass A < δ →
      |Thermal.Vacuum.secant (Tree.lift A) t - curvature (opposite N) (Tree.lift A)| ≤
        C * (|t| * ComplexLink.length A) * Forest.mass A := by
  obtain ⟨T⟩ := uniform
  have hr := T.pos
  exact ⟨T.radius^2,(2/T.radius)^3,by positivity,by positivity,
    fun A _ ht h => T.secant (opposite _) ht h⟩

end ChargeLimit.Massless
