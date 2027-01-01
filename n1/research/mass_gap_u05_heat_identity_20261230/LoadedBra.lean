import ThermalWords.Saturated

/-! An exact differential constraint on the loaded bra, valid on any state killed by the full field. -/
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
variable {T : A}

def projected (F : Fermions (Slot n) A) (m : ℝ) : A →ₗ[ℂ] ℂ where
  toFun T := F.vacuum (flow (insertion F) m * T)
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp [mul_smul_comm]

theorem loaded_left (h : Filled F occupation) (m : ℝ) (i : Slot n) (T : A) :
    projected F m (surplus F i * T) + (m:ℂ) * projected F m (col F false i * T) = 0 := by
  have e := surplus_kills F h i (flow (insertion F) m * T)
  rw [← mul_assoc,move_Y F h,mul_assoc,add_mul,smul_mul_assoc,← Complex.coe_smul,mul_add,
    mul_smul_comm,map_add,map_smul,smul_eq_mul] at e
  exact e

theorem projected_pair (h : Filled F occupation) (m : ℝ)
    (ht : ∀ i, col F true i * T = 0) (i j : Slot n) :
    (1-(m:ℂ)) * projected F m (col F false i * col F false j * T) =
      -charge i j * projected F m T := by
  have e := loaded_left F h m j (col F false i * T)
  have a := congrArg (fun X => projected F m (X*T)) (ac_XY F h i j)
  simp only [ac,add_mul,map_add,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,mul_assoc] at a
  have q : surplus F j * T = -(col F false j * T) := by
    rw [surplus,sub_mul,ht,zero_sub]
  rw [q,mul_neg,map_neg] at a
  rw [← mul_assoc (col F false j),pass_col F h,neg_mul,map_neg] at e
  rw [← mul_assoc (col F false i)] at a
  linear_combination e - a

#print axioms ThermalWords.projected
#print axioms ThermalWords.loaded_left
#print axioms ThermalWords.projected_pair

end ThermalWords
end
