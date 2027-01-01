import TargetBareClover.Reference

/-! Detect the central monomials in the unquotiented exterior algebra by left contraction. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

abbrev Modes := Point × Fin 4 × Fin 3 →₀ ℂ

def augment : Gluinos →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨(0 : Modes →ₗ[ℂ] ℂ),by simp⟩

def cut (i : Fin 4) (a : Fin 3) : Gluinos →ₗ[ℂ] Gluinos :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ Modes)) (Finsupp.lapply (0,i,a))

theorem cut_one (i : Fin 4) (a : Fin 3) : cut i a 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ _

theorem augment_psi (i : Fin 4) (a : Fin 3) : augment (psi i a) = 0 := by
  rw [augment,psi,bareGluino,ExteriorAlgebra.lift_ι_apply]
  rfl

theorem cut_psi (i j : Fin 4) (a b : Fin 3) :
    cut i a (psi j b) = if j = i ∧ b = a then 1 else 0 := by
  rw [cut,psi,bareGluino,ExteriorAlgebra.ι,CliffordAlgebra.contractLeft_ι]
  simp [Finsupp.single_apply,apply_ite]

theorem cut_product (i j : Fin 4) (a b : Fin 3) (v : Gluinos) :
    cut i a (psi j b * v) =
      (if j = i ∧ b = a then v else 0) - psi j b * cut i a v := by
  rw [cut,psi,bareGluino,ExteriorAlgebra.ι,CliffordAlgebra.contractLeft_ι_mul]
  simp [Finsupp.single_apply,ite_smul]

def first (i : Fin 4) (a : Fin 3) : Gluinos →ₗ[ℂ] ℂ :=
  augment.toLinearMap.comp (cut i a)

def second (i j : Fin 4) : Gluinos →ₗ[ℂ] ℂ :=
  (first j 0).comp (cut i 0)

theorem first_psi (i j : Fin 4) (a b : Fin 3) :
    first i a (psi j b) = if j = i ∧ b = a then 1 else 0 := by
  simp [first,cut_psi,apply_ite]

theorem first_product (i j k : Fin 4) (a b : Fin 3) :
    first i a (psi j b * psi k b) = 0 := by
  simp [first,cut_product,apply_ite,augment_psi]

end
end TargetBareClover

#print axioms TargetBareClover.Modes
#print axioms TargetBareClover.augment
#print axioms TargetBareClover.cut
#print axioms TargetBareClover.cut_one
#print axioms TargetBareClover.augment_psi
#print axioms TargetBareClover.cut_psi
#print axioms TargetBareClover.cut_product
#print axioms TargetBareClover.first
#print axioms TargetBareClover.second
#print axioms TargetBareClover.first_psi
#print axioms TargetBareClover.first_product
