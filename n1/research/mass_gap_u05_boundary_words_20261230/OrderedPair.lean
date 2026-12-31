import BoundaryWords.MassPair

/-! Wick subtraction is exactly one per spin-colour slot. Removing it changes the inverse by the identity, including the sign. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}

theorem ordered_unit (n : ℕ) [NeZero n] : order (1:Obs n) = 1 := by
  rw [← mon_nil,order_mon,orderWord,mon_nil]

theorem order_letter (i : Slot n) :
    order (FreeAlgebra.ι ℂ i) = FreeAlgebra.ι ℂ i := by
  rw [← mul_one (FreeAlgebra.ι ℂ i),order_left,ordered_unit,(cut_one _).1,map_zero,sub_zero]

theorem cut_charge (i : Slot n) : leftCut (contact i) (LatticeGap.row (charge i)) = 1 := by
  have t (j : Slot n) : leftCut (contact i) (FreeAlgebra.ι ℂ j) =
      charge i j • (1 : Obs n) := by
    rw [← mul_one (FreeAlgebra.ι ℂ j),front_left,(cut_one _).1,mul_zero,sub_zero]
    rfl
  have u := Matrix.mul_eq_one_comm.mp (ThermalWords.charge_unit n)
  rw [show star (charge (n:=n)) = (charge.map star)ᵀ from rfl,charge_real] at u
  have q : ∑ j, charge i j * charge i j = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,if_pos rfl]
      using congrArg (fun M : Op n => M i i) u
  simp only [LatticeGap.row,map_sum,map_smul,t,smul_smul,← Finset.sum_smul,q,one_smul]

theorem order_pair (i : Slot n) : order (rawPair i) = rawPair i - 1 := by
  rw [rawPair,order_left,cut_charge,ordered_unit]
  simp only [LatticeGap.row,map_sum,map_smul,order_letter]

theorem ordered_pair (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) (i : Slot n) :
    berezin U m (order (rawPair i)) = ((massive U m)⁻¹ i i - 1) * vacuum U m := by
  rw [order_pair,map_sub,raw_pair h p b,berezin_one,sub_mul,one_mul]

#print axioms BoundaryWords.ordered_unit
#print axioms BoundaryWords.order_letter
#print axioms BoundaryWords.cut_charge
#print axioms BoundaryWords.order_pair
#print axioms BoundaryWords.ordered_pair

end BoundaryWords
end
