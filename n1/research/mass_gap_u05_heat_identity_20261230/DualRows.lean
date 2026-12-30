import ThermalWords.DualCharge
import ThermalWords.Columns

/-! No singularity at vanishing overlap. The only nonzero parameter needed here is the chosen row scale. -/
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
open XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
variable [NeZero n] {r : ℂ}

theorem mixed_anti (h : Filled F occupation) (i j : Slot n) (r : ℂ) :
    ac (mixed F r i) (mixed F r j) = 0 := by
  have e : ac (surplus F i) (col F false j) = -charge i j • (1 : A) := by
    have t : charge j i = -charge i j := by
      simpa using congrArg (fun m : Op n => m i j) (charge_transpose (n := n))
    rw [← t,← ac_XY F h,ac,ac,add_comm]
  simp only [mixed,ac_add,add_ac,ac_scale,scale_ac,e,ac_XY F h,ac_YY F h,
    ac_col F h,smul_zero,add_zero,zero_add,smul_smul,neg_smul]
  ring_nf
  module

theorem mixed_dual (h : Filled F occupation) (hr : r ≠ 0) (i j : Slot n) :
    ac (mixed F r i) (dual F r j) = if i = j then 1 else 0 := by
  have e (T : A) (f : Slot n → A) : ac T (∑ a, f a) = ∑ a, ac T (f a) := by
    simp only [ac,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  simp only [mixed,dual,e,scale_ac,ac_add,ac_scale,ac_XY F h,ac_YY F h,
    smul_zero,add_zero,← mul_smul,inv_mul_cancel_left₀ hr]
  simp [← Finset.sum_smul,mul_assoc,inv_mul_cancel_left₀ hr,orthogonal_charge,ite_smul]

omit [NeZero n] in
theorem dual_left (h : Filled F occupation) (r : ℂ) (i : Slot n) (T : A) :
    F.vacuum (dual F r i * T) = 0 := by
  simp only [dual,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,surplus_kills F h,
    smul_zero,Finset.sum_const_zero]

#print axioms ThermalWords.mixed_anti
#print axioms ThermalWords.mixed_dual
#print axioms ThermalWords.dual_left

end ThermalWords
end
