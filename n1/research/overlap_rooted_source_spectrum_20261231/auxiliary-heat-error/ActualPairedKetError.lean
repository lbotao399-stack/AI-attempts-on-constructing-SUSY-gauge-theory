import ActualCompletePairFrame
import PairedHeatKetError

/-! Actual finite linked H's all-pair coordinate state, derived size and
gap; a whole-ket fixed-cutoff estimate with explicit exponential dimension
cost. No uniform continuum bound is asserted. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.Heat
open scoped BigOperators
open Step17Source.Occupied.Native
open XuGap.ActualFiniteSU2OverlapU01 (Slot Site)
variable {N : ℕ+} {U : Paper.GaugeField (N*2)}
variable (h : Paper.Regular (Paper.fermionLinks U))

theorem actual_pair_count : Fintype.card (ActualPair h)=6*N.val^4 := by
  have hh := actualPairBasis_card h
  rw [show Fintype.card (Slot N.val)=12*N.val^4 by
    simp [Slot,Site,Fintype.card_prod]; ring] at hh
  omega

/-- Conservative gap 1/2 from owner Step02, exact dimension 6 N^4. -/
theorem actual_extracted_ket_error {u:ℝ} (hu:0≤u) :
    ‖extractedHeat (actualLam h) u-occupiedKet (actualLam h)‖≤
      ((2^(6*N.val^4):ℕ)-1:ℕ)*Real.exp (-u) := by
  have hh := paired_ket_norm_error (actualLam h) hu (actual_lam_gap h)
  rw [actual_pair_count h,show -2*u*(1/2:ℝ)= -u by ring] at hh
  exact hh

theorem actual_endword_error {u:ℝ} (hu:0≤u) (L:PairKet (ActualPair h)→L[ℂ]ℂ) :
    ‖L (extractedHeat (actualLam h) u)-L (occupiedKet (actualLam h))‖≤
      ‖L‖*(((2^(6*N.val^4):ℕ)-1:ℕ)*Real.exp (-u)) := by
  rw [←map_sub]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (actual_extracted_ket_error h hu) (norm_nonneg _))

#print axioms actual_pair_count
#print axioms actual_extracted_ket_error
#print axioms actual_endword_error
end Step18Aux.Heat
