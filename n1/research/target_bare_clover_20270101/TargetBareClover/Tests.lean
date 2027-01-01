import TargetBareClover.Coefficients

/-! The two chiral coefficients and the 24 possible first-degree probes are separated at the same site. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

theorem first_one (i : Fin 4) (a : Fin 3) : first i a 1 = 0 := by
  simp [first,cut_one]

theorem second_psi (i j k : Fin 4) (a : Fin 3) : second i j (psi k a) = 0 := by
  simp [second,cut_psi,apply_ite,first_one]

theorem second_one (i j : Fin 4) : second i j 1 = 0 := by
  simp [second,cut_one]

theorem second_product (i j k l : Fin 4) (a : Fin 3) :
    second i j (psi k a * psi l a) =
      (if k = i ∧ a = 0 then (if l = j ∧ a = 0 then 1 else 0) else 0) -
      (if l = i ∧ a = 0 then (if k = j ∧ a = 0 then 1 else 0) else 0) := by
  rw [second,LinearMap.comp_apply,cut_product,cut_psi]
  simp only [map_sub,mul_ite,mul_one,mul_zero]
  congr 1 <;> split <;> simp only [map_zero,first_psi]

theorem first_bilinear (i : Fin 4) (a : Fin 3) (b : Bool) (U : Links) :
    first i a (evaluate U (bilinear b)) = 0 := by
  rw [read_bilinear]
  cases b <;> simp only [map_sub,map_smul,map_nsmul,first_one,map_sum,wedge,
    Bool.false_eq_true,↓reduceIte,first_product,Finset.sum_const_zero,smul_zero,
    sub_zero]

theorem as_psi (i : Fin 4) (a : Fin 3) : bareGluino (0,i,a) = psi i a := rfl

theorem first_strength (i j k : Fin 4) (a : Fin 3) (U : Links) :
    first k a (evaluate U (strength i j k)) = clover U i j a := by
  simp only [read_strength,map_sum,map_smul,smul_eq_mul,as_psi,first_psi]
  simp

theorem second_strength (i j k l r : Fin 4) (U : Links) :
    second k l (evaluate U (strength i j r)) = 0 := by
  simp only [read_strength,map_sum,map_smul,as_psi,second_psi,smul_zero,
    Finset.sum_const_zero]

def chiral (b : Bool) : Gluinos →ₗ[ℂ] ℂ :=
  if b then second 0 1 else second 2 3

theorem chiral_bilinear (b d : Bool) (U : Links) :
    chiral b (evaluate U (bilinear d)) =
      if d = b then (if b then 2 else -2 : ℂ) else 0 := by
  rw [read_bilinear]
  cases d <;> cases b <;>
    simp only [chiral,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      map_sub,map_smul,map_nsmul,second_one,map_sum,wedge,second_product]
  all_goals simp +decide

end
end TargetBareClover

#print axioms TargetBareClover.first_one
#print axioms TargetBareClover.second_psi
#print axioms TargetBareClover.second_one
#print axioms TargetBareClover.second_product
#print axioms TargetBareClover.first_bilinear
#print axioms TargetBareClover.first_strength
#print axioms TargetBareClover.second_strength
#print axioms TargetBareClover.chiral
#print axioms TargetBareClover.chiral_bilinear
