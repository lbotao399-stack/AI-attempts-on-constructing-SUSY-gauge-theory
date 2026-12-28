import TubeSymbol

/-! # Uniform quadratic control of the spectral exponential -/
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


variable {s : Set FourMomentum} {z w : Tube}

theorem tube_weighted_price (a : tubeDamped s z k r) (hr : 0 < r)
    (h : ‖w‖ ≤ r/2) (p : FourMomentum) :
    ‖p‖^2 * (Real.exp ‖w p‖ * ‖tubeSymbol s z p‖) ≤
      Real.exp k * (2/(r/2)^2) := by
  by_cases hp : p ∈ s
  · rw [tubeSymbol,indicator_of_mem hp,Complex.norm_exp,← Real.exp_add]
    have b := (w.le_opNorm p).trans (mul_le_mul_of_nonneg_right h (norm_nonneg p))
    have c : ‖w p‖ + (z p).re ≤ k + -‖p‖ * (r/2) := by linarith [a p hp]
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr c) (sq_nonneg _)).trans
    rw [Real.exp_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simpa using edge_factorial 2 (norm_nonneg p) (half_pos hr)
  rw [tubeSymbol,indicator_of_not_mem hp,norm_zero,mul_zero,mul_zero]
  positivity

theorem tube_symbol_error (a : tubeDamped s z k r) (hr : 0 < r)
    (h : ‖w‖ ≤ r/2) (p : FourMomentum) :
    ‖tubeSymbol s (z+w) p - tubeSymbol s z p - w p * tubeSymbol s z p‖ ≤
      ‖w‖^2 * (3 * (Real.exp k * (2/(r/2)^2))) := by
  have e : tubeSymbol s (z+w) p - tubeSymbol s z p - w p * tubeSymbol s z p =
      (Complex.exp (w p) - 1 - w p) * tubeSymbol s z p := by
    by_cases hp : p ∈ s
    · simp only [tubeSymbol,indicator_of_mem hp,ContinuousLinearMap.add_apply,Complex.exp_add]
      ring
    simp [tubeSymbol,hp]
  rw [e,norm_mul]
  have b := pow_le_pow_left₀ (norm_nonneg _) (w.le_opNorm p) 2
  calc
    _ ≤ 3 * (‖w‖ * ‖p‖)^2 * Real.exp ‖w p‖ * ‖tubeSymbol s z p‖ :=
      mul_le_mul_of_nonneg_right ((tube_exponential_error _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left b (by norm_num)) (Real.exp_pos _).le)) (norm_nonneg _)
    _ = ‖w‖^2 * (3 * (‖p‖^2 * (Real.exp ‖w p‖ * ‖tubeSymbol s z p‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tube_weighted_price a hr h p) (by norm_num)) (by positivity)

omit [CompleteSpace H] in
theorem tube_read_error (J : JointSpectrum H) (hs : MeasurableSet s)
    (a : tubeDamped s z k r) (hr : 0 < r) (h : ‖w‖ ≤ r/2) :
    ‖J.read (tubeSymbol s (z+w)) - J.read (tubeSymbol s z) -
      J.read (fun p => w p * tubeSymbol s z p)‖ ≤
      ‖w‖^2 * (3 * (Real.exp k * (2/(r/2)^2))) := by
  have b := tube_bounded hs (tube_shift a h) (half_pos hr)
  have c := tube_bounded hs a hr
  have u := tube_slope_bounded hs a hr w
  rw [← J.sub b c,← J.sub (b.diff c) u]
  exact J.cost ((b.diff c).diff u) _ (tube_symbol_error a hr h)

#print axioms XuGap.EnergyUnits.tube_weighted_price
#print axioms XuGap.EnergyUnits.tube_symbol_error
#print axioms XuGap.EnergyUnits.tube_read_error

end EnergyUnits
end XuGap
