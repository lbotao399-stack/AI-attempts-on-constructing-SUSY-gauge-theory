import SeaFilter.Interior

/-! Identify the trace count with the literal number of energy eigenvalues in a set, repeated with their full multiplicity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n]

theorem count_diagonal (U : Config n) (c : ℝ) :
    count U c = ∑ j : Slot n, if energyEigen U j = c^2 then (1:ℝ) else 0 := by
  unfold count heightProjection energyMask spec
  rw [Matrix.trace_mul_comm,← mul_assoc,energyFrame_unitary_left,one_mul]
  simp [Matrix.trace,Complex.re_sum,apply_ite]

theorem one_slot (U : Config n) (W : Set ℝ) (j : Slot n) :
    (∑ c ∈ inWindow U W, if energyEigen U j = c^2 then (1:ℝ) else 0) =
      if Real.sqrt (energyEigen U j) ∈ W then 1 else 0 := by
  let r := Real.sqrt (energyEigen U j)
  have p : r ∈ spectrumRows U := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have e (c) (hc : c ∈ inWindow U W) (h : energyEigen U j = c^2) : c = r := by
    unfold r
    rw [h,Real.sqrt_sq (height_nonneg (mem_window hc).1)]
  by_cases h : r ∈ W
  · have he : r ∈ inWindow U W := Finset.mem_filter.mpr ⟨p,h⟩
    rw [Finset.sum_eq_single_of_mem r he]
    · rw [if_pos (Real.sq_sqrt (energy_eigen_nonnegative U j)).symm,if_pos h]
    · intro c hc ne
      exact if_neg (fun eq => ne (e c hc eq))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c hc => if_neg (fun eq => h ?_)
    rw [← e c hc eq]
    exact (mem_window hc).2

theorem occupancy_card (U : Config n) (W : Set ℝ) :
    occupancy U W =
      ((Finset.univ.filter (fun j : Slot n => Real.sqrt (energyEigen U j) ∈ W)).card : ℝ) := by
  simp only [occupancy,count_diagonal]
  rw [Finset.sum_comm]
  simp only [one_slot]
  simp only [← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one]

#print axioms XuGap.SeaFilter.count_diagonal
#print axioms XuGap.SeaFilter.one_slot
#print axioms XuGap.SeaFilter.occupancy_card

end XuGap.SeaFilter
