import TargetBareClover.Strength
import TargetReconstruction.Bare.AdjointAux1
import TargetFree.Chiral

/-! Both chiral determinants, including explicit product order in the real structure. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetFree Matrix

def psi (i : Fin 4) (a : Fin 3) := bareGluino (0,i,a)

theorem linear_pair (i j : Fin 4) (a : Fin 3) (w x y z : ℂ) (h : w*z - x*y = 1) :
    (w • psi i a + x • psi j a) * (y • psi i a + z • psi j a) =
      psi i a * psi j a := by
  have s : psi j a * psi i a = -(psi i a * psi j a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have nil (k : Fin 4) : psi k a * psi k a = 0 :=
    ExteriorAlgebra.ι_sq_zero _
  calc
    _ = (w*z - x*y) • (psi i a * psi j a) := by
      simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,nil,smul_zero,s]
      module
    _ = _ := by rw [h,one_smul]

def wedge (b : Bool) (a : Fin 3) : Gluinos :=
  if b then psi 0 a * psi 1 a else psi 2 a * psi 3 a

theorem read_wedge (b : Bool) (U : Links) :
    evaluate U (spinPair (chirality b)) = ∑ a, wedge b a := by
  simp only [spinPair,map_sum,map_mul,read_letter]
  cases b <;> rfl

theorem turn_wedge (M : Mat) (A B : SL2) (b : Bool) (a : Fin 3) :
    turnGluinos M (liftSpin A B) (wedge b a) = wedge b a := by
  have e (i : Fin 4) : turnGluinos M (liftSpin A B) (psi i a) =
      ∑ β, liftSpin A B i β • psi β a := by
    simp only [psi,BareTurned.gluino,Matrix.mulVec_zero]
  cases b <;> simp only [wedge,Bool.false_eq_true,↓reduceIte,map_mul,e] <;>
    simp only [BareAdjoint.spin_eq,Fin.sum_univ_four]
  · simpa using linear_pair 2 3 a (B.val 0 0) (B.val 1 0) (B.val 0 1) (B.val 1 1)
      (by rw [mul_comm (B.val 1 0),← det_fin_two,B.property])
  · simpa using linear_pair 0 1 a (A.val 1 1) (-A.val 0 1) (-A.val 1 0) (A.val 0 0)
      (by rw [mul_comm (A.val 1 1),neg_mul_neg,← det_fin_two,A.property])

theorem mirror_wedge {τ : Gluinos →ₛₗ[starRingEnd ℂ] Gluinos} (h : IsAdjoint τ)
    (b : Bool) (a : Fin 3) : τ (wedge b a) = - wedge (!b) a := by
  have e (i : Fin 4) : τ (psi i a) = ∑ β, BareAdjoint.C β i • psi β a := by
    simp only [psi,h.gluino,Matrix.mulVec_zero,BareAdjoint.C,Matrix.neg_apply]
  cases b <;> simp [wedge,h.mul,e,BareAdjoint.C_eq,Fin.sum_univ_four]

end
end TargetBareClover

#print axioms TargetBareClover.psi
#print axioms TargetBareClover.linear_pair
#print axioms TargetBareClover.wedge
#print axioms TargetBareClover.read_wedge
#print axioms TargetBareClover.turn_wedge
#print axioms TargetBareClover.mirror_wedge
