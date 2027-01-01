import TargetBareClover.Kernel

/-! An explicit algebraic left inverse for the 26 oriented bare labels. It uses no unknown interaction functional. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion
open scoped Classical

def read (l : Field) : Bare →ₗ[ℂ] ℂ :=
  match l with
  | .bilinear b =>
    (if b then (2:ℂ) else -2)⁻¹ •
      ((chiral b).comp (evaluate (fun _ => 1)).toLinearMap)
  | .strength i j α =>
    (4:ℂ) • ((first α 2).comp (evaluate (pulse i j phaseLink)).toLinearMap)

theorem read_b (b : Bool) (l : Field) :
    read (.bilinear b) (centered l) = if l = .bilinear b then 1 else 0 := by
  cases l with
  | bilinear d =>
    simp only [read,centered,LinearMap.smul_apply,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,chiral_bilinear,smul_eq_mul]
    cases b <;> cases d <;> norm_num
  | strength i j α =>
    cases b <;> simp [read,centered,chiral,second_strength]

theorem read_s {i j : Fin 4} (ij : i < j) (α : Fin 4)
    {l : Field} (o : oriented l) :
    read (.strength i j α) (centered l) = if l = .strength i j α then 1 else 0 := by
  cases l with
  | bilinear d => simp [read,centered,first_bilinear]
  | strength k l β =>
      change k < l at o
      simp only [read,centered,LinearMap.smul_apply,LinearMap.comp_apply,
        AlgHom.toLinearMap_apply,test_strength,pulse_clover ij o,phase_signal,
        Field.strength.injEq,smul_eq_mul]
      by_cases e : k = i <;> by_cases f : l = j <;> by_cases h : β = α <;>
        norm_num [e,f,h]

theorem on_coordinates (l r : Index) :
    read l.val (centered r.val) = if r = l then 1 else 0 := by
  rcases l with ⟨b | ⟨i,j,α⟩,h⟩
  · rw [read_b]
    simp [Subtype.ext_iff]
  · rw [read_s h α r.property]
    simp [Subtype.ext_iff]

theorem recover (u : Field → ℂ) (l : Index) :
    read l.val (reference u) = reduce u l := by
  rw [via_basis,map_sum]
  simp only [map_smul,on_coordinates,smul_eq_mul]
  simp

theorem exact_kernel (u : Field → ℂ) :
    reference u = 0 ↔ symmetric u := by
  refine ⟨fun h => ?_,cancel⟩
  have d : reduce u = 0 := by
    funext l
    rw [← recover,h,map_zero,Pi.zero_apply]
  have k := remainder u
  simpa [d,expand] using k

end
end TargetBareClover

#print axioms TargetBareClover.read
#print axioms TargetBareClover.read_b
#print axioms TargetBareClover.read_s
#print axioms TargetBareClover.on_coordinates
#print axioms TargetBareClover.recover
#print axioms TargetBareClover.exact_kernel
