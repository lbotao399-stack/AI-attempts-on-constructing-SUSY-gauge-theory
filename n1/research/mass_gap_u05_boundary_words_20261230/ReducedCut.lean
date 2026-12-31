import BoundaryWords.RearCut

/-! After deleting one letter the parity at the opposite end flips. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}

omit [NeZero n] in
theorem short_sign (w : List (Slot n)) (j : Fin w.length) :
    -((-1:ℂ)^(w.eraseIdx j).length) = (-1:ℂ)^w.length := by
  have b := j.isLt
  rw [List.length_eraseIdx_of_lt b,show w.length = w.length - 1 + 1 by omega]
  rw [Nat.add_sub_cancel,pow_succ,mul_neg_one]

theorem rear_short (f g : Slot n → ℂ) (i : Slot n) (w : List (Slot n)) :
    rearCut g (FreeAlgebra.ι ℂ i * leftCut f (mon w)) =
      FreeAlgebra.ι ℂ i * rearCut g (leftCut f (mon w)) +
        ((-1:ℂ)^w.length * g i) • leftCut f (mon w) := by
  rw [front_mon,removeLetter,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm,map_smul,rear_cons,map_smul,mul_smul_comm,smul_sub,
    ← short_sign w j,neg_mul,neg_smul,← sub_eq_add_neg]
  congr 1
  exact smul_comm _ _ _

#print axioms BoundaryWords.short_sign
#print axioms BoundaryWords.rear_short

end BoundaryWords
end
