import ResidualLaw.SeaWindowLaw

/-! At any nonnegative physical width one can avoid the inverse
mass losses if the two paired original insertions admit their
mass-linear estimate. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
open OriginalMeasure.Occupied hiding heights
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω : Type*} [MeasurableSpace Ω]
    {s : ActualU1ResidualStage} {d : ℕ} {L θ : ℝ}

variable (D : SeaDraw s.reference Ω)
local notation "ν" => sea s.reference D.law D.links s.mass
variable (v u : Ω → s.reference.slots → ℂ) (bv : Measurable v) (bu : Measurable u)
    (hv : ∀ ω, v ω ᵥ* chir = -(v ω)) (hu : ∀ ω, u ω ᵥ* chir = u ω)
    {P κ : ℝ} (hk : 0 ≤ κ)

variable (hr : 0 < s.rho) (ha : s.reference.spacing ≤ 1)

include hr ha in
theorem sea_window_moment (l : Ω → Line s.reference.geometry.n)
    (hl : Measurable fun ω => (l ω).row)
    (f : ∀ ω, gaugeDensity s.reference.beta (D.links ω) ≠ 0 →
      rowSize (l ω).row ≤ Real.sqrt s.reference.spacing * P)
    (pair : (∫ ω, sea_original_pair s D.links l ω ∂D.law) ≤ P^2*s.rho) :
    (∫ ω, strength s D.links (fun w => (l w).row) ω ^ 2 ∂ν) ≤
      (3*P^2) / s.reference.spacing := by
  rw [(sea_exact_moment s D.law D.links D.measurable hr l D.original hl f).2]
  have a := s.reference.spacing_pos
  have b := residual_mass_pos s hr
  have m : s.mass ≤ 1 := s.mass_le_one
  have u := (sea_history_size_integral s D.law D.links D.measurable D.original hr _ hl f).2
  refine (add_le_add u (mul_le_mul_of_nonneg_left pair
    (show 0 ≤ (1+s.mass)/s.mass by positivity))).trans ?_
  rw [mul_pow,Real.sq_sqrt a.le,div_mul_eq_mul_div]
  have e : (1+s.mass)*(P^2*s.rho) / s.mass = (1+s.mass)*P^2/s.reference.spacing := by
    unfold ActualU1ResidualStage.mass
    field_simp
    ring
  rw [e,← le_sub_iff_add_le,← sub_div]
  apply (le_div_iff₀ a).mpr
  have p := mul_le_mul_of_nonneg_right (pow_le_one₀ a.le ha (n:=2)) (sq_nonneg P)
  nlinarith only [p,mul_le_mul_of_nonneg_right m (sq_nonneg P)]

variable (x y : Ω → Line s.reference.geometry.n)
    (bx : Measurable fun ω => (x ω).row) (by' : Measurable fun ω => (y ω).row)
    (hx : ∀ ω, (x ω).row ᵥ* chir = -(x ω).row) (hy : ∀ ω, (y ω).row ᵥ* chir = (y ω).row)
    (fx : ∀ ω, gaugeDensity s.reference.beta (D.links ω) ≠ 0 →
      rowSize (x ω).row ≤ Real.sqrt s.reference.spacing * P)
    (fy : ∀ ω, gaugeDensity s.reference.beta (D.links ω) ≠ 0 →
      rowSize (y ω).row ≤ Real.sqrt s.reference.spacing * P)
    (px : (∫ ω, sea_original_pair s D.links x ω ∂D.law) ≤ P^2*s.rho)
    (py : (∫ ω, sea_original_pair s D.links y ω ∂D.law) ≤ P^2*s.rho)

include bx by' hx hy fx fy px py hk hr ha in
theorem sea_opposite_measured :
    Integrable (window s D.links (fun ω => (x ω).row) (fun ω => (y ω).row) κ) ν ∧
    (∫ ω, window s D.links (fun t => (x t).row) (fun t => (y t).row) κ ω ∂ν) ≤
      (1-s.mass)*κ*(3*P^2) :=
  integrated_opposite s D.law D.links _ _ D.measurable hr hx hy hk
    (sea_window_borel D _ _ bx by' κ)
    (sea_history_strength s D.law D.links D.measurable D.original hr _ bx fx)
    (sea_history_strength s D.law D.links D.measurable D.original hr _ by' fy)
    (sea_window_moment D hr ha x bx fx px)
    (sea_window_moment D hr ha y by' fy py)

#print axioms XuGap.sea_window_moment
#print axioms XuGap.sea_opposite_measured
end XuGap
