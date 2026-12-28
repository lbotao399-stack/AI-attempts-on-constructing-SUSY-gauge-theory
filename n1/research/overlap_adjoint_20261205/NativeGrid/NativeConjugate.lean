import NativeSlots

/-!
# Exact unitary conjugation on the native full matrices
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config Slot Op)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphBound
open Matrix
variable {n : ℕ} [NeZero n]
variable (M N : Matrix (FullIndex n) (FullIndex n) ℂ)

theorem pull_add : pullMatrix (M+N) = pullMatrix M + pullMatrix N := by
  ext i j
  simp only [pullMatrix,Matrix.add_apply,mul_add,add_mul]

theorem pull_zero (n : ℕ) [NeZero n] :
    pullMatrix (0 : Matrix (FullIndex n) (FullIndex n) ℂ) = 0 := by
  ext i j
  simp [pullMatrix]

theorem pull_mul : pullMatrix (M*N) = pullMatrix M * pullMatrix N := by
  ext i j
  simp only [pullMatrix,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [←Equiv.sum_comp (nativeSlot n)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc,←mul_assoc (star (spinPhase k.2.1)) (spinPhase k.2.1),
    phase_star,one_mul]

theorem pull_star : pullMatrix Mᴴ = (pullMatrix M)ᴴ := by
  ext i j
  simp only [pullMatrix,Matrix.conjTranspose_apply,StarMul.star_mul,star_star,mul_assoc]

theorem pull_action (v : Fields n) :
    nativeVector n (onFields (pullMatrix M) v) = M *ᵥ nativeVector n v := by
  funext a
  obtain ⟨i,rfl⟩ := (nativeSlot n).surjective a
  apply mul_left_cancel₀ (show spinPhase i.2.1 ≠ 0 from norm_ne_zero_iff.mp
    (by rw [phase_norm]; norm_num))
  rw [←physical_entry,flatten_onFields]
  simp only [mulVec,dotProduct,Finset.mul_sum]
  rw [←Equiv.sum_comp (nativeSlot n)]
  apply Finset.sum_congr rfl
  intro j _
  rw [physical_entry]
  simp only [pullMatrix,mul_assoc,←mul_assoc (star (spinPhase j.2.1)) (spinPhase j.2.1),
    phase_star,one_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pull_add
#print axioms XuGap.MagneticGrid.pull_zero
#print axioms XuGap.MagneticGrid.pull_mul
#print axioms XuGap.MagneticGrid.pull_star
#print axioms XuGap.MagneticGrid.pull_action
