import TargetMagneticSupport.Colour
import TargetMagneticSupport.Seam

/-! Diagonal colour transport. Each link depends only on its own coordinate. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

theorem lift_adj (i : Fin 4) (a b : Fin 3) :
    adjoint (lift i) a b = coeff i a * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
  by_cases t : i = 0
  · subst i
    exact adj_g a b
  by_cases r : i = 1
  · subst i
    exact adj_h a b
  simp [lift,coeff,flips,t,r,adjoint_one]

def signAt (b x : Lattice N) (i : Fin 4) (a : Fin 3) : ℂ :=
  if x i = b i then coeff i a else 1

theorem real_sign (b x : Lattice N) (i : Fin 4) (a : Fin 3) :
    star (signAt b x i a) = signAt b x i a := by
  unfold signAt coeff
  split_ifs <;> simp

theorem square_sign (b x : Lattice N) (i : Fin 4) (a : Fin 3) :
    signAt b x i a * signAt b x i a = 1 := by
  unfold signAt coeff
  split_ifs <;> simp

theorem diagonal (b x : Lattice N) (i : Fin 4) (a d : Fin 3) :
    adjoint (seamAt b (x,i)) a d = signAt b x i a * (1 : Matrix (Fin 3) (Fin 3) ℂ) a d := by
  by_cases t : x i = b i
  · simp [seamAt,signAt,t,lift_adj]
  simp [seamAt,signAt,t,adjoint_one]

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.lift_adj
#print axioms TargetMagneticSupport.signAt
#print axioms TargetMagneticSupport.real_sign
#print axioms TargetMagneticSupport.square_sign
#print axioms TargetMagneticSupport.diagonal
