import ThermalWords.Quadratic

/-! Exact passage through both endcaps. Each generator produces just one additional column. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]

omit [CompleteSpace A] in
theorem init_commute (h : Filled F occupation) (i : Slot n) :
    Commute (surplus F i) (initial F) := by
  rw [initial_blocks F h]
  exact sub_eq_zero.mp (bracket_zero (ac_YY F h) i)

omit [NeZero n] [CompleteSpace A] in
theorem mass_commute (h : Filled F occupation) (i : Slot n) :
    Commute (col F false i) (insertion F) := by
  rw [mass_blocks F h]
  exact Commute.neg_right (sub_eq_zero.mp (bracket_zero (ac_col F h false) i))

theorem move_X (h : Filled F occupation) (i : Slot n) :
    col F false i * exponential (initial F) = exponential (initial F) * col F true i := by
  have t : bracket (col F false i) (initial F) = surplus F i := by
    rw [initial_blocks F h]
    have e := paired_bracket (x := col F false) (y := surplus F)
      (d := 1) (fun j k => by rw [one_smul,ac_XY F h]) i
    exact e.trans (one_smul _ _)
  simpa [flow,surplus] using affine_flow (X := col F false i) (B := initial F)
    t (init_commute F h i) 1

theorem move_Y (h : Filled F occupation) (i : Slot n) (m : ℝ) :
    surplus F i * flow (insertion F) m =
      flow (insertion F) m * (surplus F i + m • col F false i) := by
  have t : bracket (surplus F i) (insertion F) = col F false i := by
    rw [mass_blocks F h,map_neg,paired_bracket (ac_YX F h),neg_one_smul,neg_neg]
  exact affine_flow t (mass_commute F h i) m

#print axioms ThermalWords.init_commute
#print axioms ThermalWords.mass_commute
#print axioms ThermalWords.move_X
#print axioms ThermalWords.move_Y

end ThermalWords
end
