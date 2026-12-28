import XuGap.ChiralModes

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The signed physical index is even; no four-divisibility assumption
-/

open Module

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

def indexValue : ℤ :=
  (finrank ℂ (plusModes r U):ℤ) - (finrank ℂ (minusModes r U):ℤ)

theorem count_herm : modeCount r U = finrank ℂ (LinearMap.ker (hermD U).mulVecLin) := by
  have e : LinearMap.ker (hermD U).mulVecLin = LinearMap.ker (r.actualD U).mulVecLin := by
    ext v
    exact hermitian_kernel r U v
  rw [e]
  rfl

variable (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem count_chiral : finrank ℂ (plusModes r U) + finrank ℂ (minusModes r U) = modeCount r U := by
  rw [plus_fixed r U ha,minus_fixed r U ha,count_herm]
  have h := (count_formula (actual_axial U r.beta ha)).1
  unfold fixedDim at h
  exact_mod_cast h

theorem axial_index : (axialQ U).trace = (indexValue r U:ℂ) := by
  rw [indexValue,plus_fixed r U ha,minus_fixed r U ha,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast]
  exact (count_formula (actual_axial U r.beta ha)).2.symm

theorem index_even : Even (indexValue r U) := by
  obtain ⟨p,hp⟩ := plus_even r U ha
  obtain ⟨m,hm⟩ := minus_even r U ha
  refine ⟨(p:ℤ) - m,?_⟩
  rw [indexValue,hp,hm]
  omega

theorem index_bound : |indexValue r U| ≤ (modeCount r U:ℤ) := by
  rw [indexValue,← count_chiral r U ha,abs_le]
  omega

theorem index_zero (h : modeCount r U = 0) : indexValue r U = 0 := by
  apply abs_nonpos_iff.mp
  simpa only [h,Nat.cast_zero] using index_bound r U ha

#print axioms XuGap.OriginalMeasure.count_herm
#print axioms XuGap.OriginalMeasure.count_chiral
#print axioms XuGap.OriginalMeasure.axial_index
#print axioms XuGap.OriginalMeasure.index_even
#print axioms XuGap.OriginalMeasure.index_bound
#print axioms XuGap.OriginalMeasure.index_zero

end XuGap.OriginalMeasure
