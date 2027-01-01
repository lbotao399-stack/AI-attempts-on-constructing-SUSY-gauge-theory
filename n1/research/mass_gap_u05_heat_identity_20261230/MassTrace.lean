import ThermalWords.LoadedBra

/-! The mass trace counts two pairs for each site and color. -/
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

def pairCount (n : ℕ) := Fintype.card (Site n) * 3 * 2

theorem double_count (n : ℕ) : 2 * pairCount n = slotCount n := by
  simp [pairCount,Site,slotCount_eq,Fintype.card_prod]
  ring

theorem projected_block (h : Filled F occupation) (m : ℝ) (ht : ∀ i, col F true i * T = 0)
    (p : Site n) (c : Fin 3) :
    (1-(m:ℂ)) * projected F m (massPair F p c * T) =
      -2 * projected F m T := by
  have a := projected_pair F h m ht (p,0,c) (p,1,c)
  have b := projected_pair F h m ht (p,2,c) (p,3,c)
  rw [show charge (p,0,c) (p,1,c) = -1 from by
    rw [charge,XuGap.OriginalMeasure.charge_entries]
    simp [liftSpin]] at a
  rw [show charge (p,2,c) (p,3,c) = 1 from by
    rw [charge,XuGap.OriginalMeasure.charge_entries]
    simp only [liftSpin,ite_true,and_self]
    rfl] at b
  rw [insert_pair F h,pairBlock,neg_mul,sub_mul _ _ T,map_neg,map_sub]
  linear_combination b-a

theorem projected_trace (h : Filled F occupation) (m : ℝ) (ht : ∀ i, col F true i * T = 0) :
    (1-(m:ℂ)) * projected F m (insertion F * T) =
      -(pairCount n : ℂ) * projected F m T := by
  simp only [insertion,Finset.sum_mul,map_sum,Finset.mul_sum,projected_block F h m ht]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pairCount,Nat.cast_mul,
    Nat.cast_ofNat]
  ring

#print axioms ThermalWords.pairCount
#print axioms ThermalWords.double_count
#print axioms ThermalWords.projected_block
#print axioms ThermalWords.projected_trace

end ThermalWords
end
