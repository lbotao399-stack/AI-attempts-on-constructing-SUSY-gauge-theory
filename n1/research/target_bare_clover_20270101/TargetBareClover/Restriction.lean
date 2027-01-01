import TargetBareClover.Forward
import TargetBareClover.Reader
import TargetBareClover.Difference

/-! Reading actual on-site exterior coefficients by a linear restriction, without dividing by a field-dependent Pfaffian. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

variable {n : ℕ+} (x : Lattice n)

def pick : (Component n → ℂ) →ₗ[ℂ] Modes :=
  ∑ i : Fin 4, ∑ a : Fin 3, (Finsupp.lsingle (0,i,a)).comp (LinearMap.proj (x,i,a))

def back : Grassmann n →ₐ[ℂ] Gluinos := ExteriorAlgebra.map (pick x)

theorem back_letter (α : Fin 4) (a : Fin 3) :
    back x (gluino (x,α,a)) = psi α a := by
  rw [back,Paper.gluino,ExteriorAlgebra.map_apply_ι,psi,bareGluino]
  congr 1
  simp [pick,LinearMap.sum_apply,Pi.single_apply,apply_ite]
  rw [Finset.sum_eq_single α]
  · simp
  · intro i _ h
    simp [h]
  · simp

theorem back_center (U : GaugeField (n*2)) (l : Field) :
    back x (bareField x U (centered l)) = evaluate (seenLinks x U) (centered l) := by
  have h (i : Fin 4) (a : Fin 3) :
      back x (seenGluinos x (psi i a)) = psi i a := by
    rw [psi,center_psi,back_letter,as_psi]
  rw [site_evaluation]
  cases l with
  | bilinear b =>
    cases b <;> simp only [centered,read_bilinear,map_sub,map_smul,map_nsmul,map_sum,
      map_one,wedge,Bool.false_eq_true,↓reduceIte,map_mul,h]
  | strength i j α =>
    simp only [centered,read_strength,map_sum,map_smul,as_psi,h]

theorem coefficient (U : GaugeField (n*2)) (i j α : Fin 4) (a : Fin 3) :
    first α a (back x (latticeField x U (.strength i j α) -
      bareField x U (strength i j α))) = delta x i j a U := by
  rw [exact_difference]
  simp only [map_sum,map_smul,back_letter,first_psi,smul_eq_mul]
  simp [delta]

end
end TargetBareClover

#print axioms TargetBareClover.pick
#print axioms TargetBareClover.back
#print axioms TargetBareClover.back_letter
#print axioms TargetBareClover.back_center
#print axioms TargetBareClover.coefficient
