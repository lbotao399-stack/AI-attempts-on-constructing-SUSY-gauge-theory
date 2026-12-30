import TwistedVacuum.Excitations

/-! The two chiralities have opposite choices of creation and removal in the filled state. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ}

theorem independent (n : ℕ) :
    PairedState (bitFermions (occupation (n := n))).vacuum restorePair excite where
  up i := by
    rw [restorePair,← Matrix.conjTranspose_mul,excite_nil,Matrix.conjTranspose_zero]
  down i := excite_nil i
  uu i j _ := by
    change (excite i)ᴴ * (excite j)ᴴ = (excite j)ᴴ * (excite i)ᴴ
    rw [← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,(excite_commute j i).eq]
  vv i j _ := excite_commute i j
  uv i j h := restore_separate i j h
  refill i := by
    rcases i with ⟨i,_|_⟩
    · rw [restore_false]
      exact (occupied_orientation n).refill i
    rw [restore_true]
    exact vacant_pair occupation (seat_spin i i (show (2:Fin 4) ≠ 3 by decide)) rfl rfl
  normalized := (bit_filled occupation).normalized
  left i T := by
    rcases i with ⟨i,_|_⟩
    · rw [excite,unfill,neg_mul,map_neg,twoActs,mul_assoc]
      exact neg_eq_zero.mpr ((bit_filled occupation).left (false,seat 0 i) (show false ≠ true by decide) _)
    rw [excite,pairMinus,twoActs,mul_assoc]
    exact (bit_filled occupation).left (true,seat 2 i) (show true ≠ false by decide) _
  right i T := by
    rcases i with ⟨i,_|_⟩
    · rw [restore_false,pairPlus,twoActs,← mul_assoc]
      exact (bit_filled occupation).right (true,seat 1 i) rfl _
    rw [restore_true,mul_neg,map_neg,twoActs,← mul_assoc]
    exact neg_eq_zero.mpr ((bit_filled occupation).right (false,seat 3 i) rfl _)

#print axioms TwistedVacuum.independent

end TwistedVacuum
end
