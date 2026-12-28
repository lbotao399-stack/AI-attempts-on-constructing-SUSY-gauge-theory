import SpinSmooth

/-! # Complex linear exponents on spectral cones and compact bands -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}


abbrev Tube := FourMomentum →L[ℝ] ℂ

def tubeSymbol (s : Set FourMomentum) (z : Tube) : FourMomentum → ℂ :=
  s.indicator fun p => Complex.exp (z p)

def tubeDamped (s : Set FourMomentum) (z : Tube) (k r : ℝ) : Prop :=
  ∀ p ∈ s, (z p).re ≤ k - r * ‖p‖

variable {s : Set FourMomentum} {z : Tube} {p : FourMomentum}

theorem tube_shift (a : tubeDamped s z k r) {w : Tube} (h : ‖w‖ ≤ r / 2) :
    tubeDamped s (z+w) k (r/2) := by
  intro p hp
  rw [ContinuousLinearMap.add_apply,Complex.add_re]
  have g := (Complex.re_le_norm (w p)).trans ((w.le_opNorm p).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg p)))
  linarith [a p hp]

theorem tube_price (a : tubeDamped s z k r) (hr : 0 < r) (j : ℕ) (p : FourMomentum) :
    ‖p‖^j * ‖tubeSymbol s z p‖ ≤ Real.exp k * ((j.factorial:ℝ)/r^j) := by
  by_cases hp : p ∈ s
  · rw [tubeSymbol,indicator_of_mem hp,Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (a p hp)) (by positivity : 0 ≤ ‖p‖^j)).trans
    rw [sub_eq_add_neg,Real.exp_add,← neg_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [neg_mul,mul_comm r,← neg_mul]
    exact edge_factorial j (norm_nonneg _) hr
  rw [tubeSymbol,indicator_of_not_mem hp,norm_zero,mul_zero]
  positivity

theorem tube_bounded (hs : MeasurableSet s) (a : tubeDamped s z k r) (hr : 0 < r) :
    BoundedSymbol (tubeSymbol s z) := by
  refine ⟨(Complex.continuous_exp.comp z.continuous).measurable.indicator hs,
    Real.exp k,fun p => ?_⟩
  simpa using tube_price a hr 0 p

theorem tube_slope_bounded (hs : MeasurableSet s) (a : tubeDamped s z k r) (hr : 0 < r)
    (w : Tube) : BoundedSymbol (fun p => w p * tubeSymbol s z p) := by
  refine ⟨w.continuous.measurable.mul (tube_bounded hs a hr).1,‖w‖ * (Real.exp k * (1/r)),?_⟩
  intro p
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (w.le_opNorm p) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using tube_price a hr 1 p) (norm_nonneg _)

theorem tube_exponential_error (x : ℂ) :
    ‖Complex.exp x - 1 - x‖ ≤ 3 * ‖x‖^2 * Real.exp ‖x‖ := by
  have h := Real.one_le_exp (norm_nonneg x)
  rcases le_or_gt ‖x‖ 1 with a|a
  · apply (Complex.norm_exp_sub_one_sub_id_le a).trans
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)]
  have b : ‖x‖ ≤ ‖x‖^2 := by nlinarith
  apply (norm_sub_le _ _).trans
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  · rw [norm_one,Complex.norm_exp]
    have c := Real.exp_le_exp.mpr (Complex.re_le_norm x)
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ ‖x‖^2 by linarith)
      (Real.exp_pos ‖x‖).le,mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)]

#print axioms XuGap.EnergyUnits.tube_shift
#print axioms XuGap.EnergyUnits.tube_price
#print axioms XuGap.EnergyUnits.tube_bounded
#print axioms XuGap.EnergyUnits.tube_slope_bounded
#print axioms XuGap.EnergyUnits.tube_exponential_error

end EnergyUnits
end XuGap
