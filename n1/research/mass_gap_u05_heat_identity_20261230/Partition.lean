import ThermalWords.Filling
import ThermalWords.Orientation

/-! The logarithmic product giving the field-dependent scalar, with its sign and starting value. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {H : Op n} (h : H.IsHermitian)
open XuGap.OriginalMeasure

def halfLog (x u : ℝ) := Real.log (Real.exp (2*u*x)+1) / 2

def partition (u : ℝ) := Real.exp (∑ i, halfLog (h.eigenvalues i) u)

theorem halfLog_derive (x u : ℝ) :
    HasDerivAt (halfLog x) (x * share u x) u := by
  have g := (((((hasDerivAt_id' u).const_mul (2:ℝ)).mul_const x).exp.add_const 1).log
    (by dsimp; positivity)).div_const 2
  convert g using 1
  simp only [share]
  ring

theorem partition_pos (u : ℝ) : 0 < partition h u := Real.exp_pos _

theorem partition_start : partition h 0 = 2^pairCount n := by
  have hc : Fintype.card (Slot n) = pairCount n * 2 := by
    rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]
    rw [mul_comm, double_count]
  have t : (∑ i, halfLog (h.eigenvalues i) 0) = (pairCount n:ℝ) * Real.log 2 := by
    simp only [halfLog,mul_zero,zero_mul,Real.exp_zero,one_add_one_eq_two,
      Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [partition,t,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem partition_derive (u : ℝ) :
    HasDerivAt (partition h) (partition h u * ∑ i, h.eigenvalues i * share u (h.eigenvalues i)) u := by
  have p := HasDerivAt.sum (u:=Finset.univ)
    (A:=fun i => halfLog (h.eigenvalues i))
    (A':=fun i => h.eigenvalues i * share u (h.eigenvalues i))
    (fun i _ => halfLog_derive (h.eigenvalues i) u)
  exact p.exp

#print axioms ThermalWords.halfLog
#print axioms ThermalWords.partition
#print axioms ThermalWords.halfLog_derive
#print axioms ThermalWords.partition_pos
#print axioms ThermalWords.partition_start
#print axioms ThermalWords.partition_derive

end ThermalWords
end
