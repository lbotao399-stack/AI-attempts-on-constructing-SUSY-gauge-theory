import TargetMagneticSupport.Diagonal

/-! Forward and reverse shifts in the original field basis. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

variable (b : Lattice N) (i : Fin 4)

theorem row (x y : Lattice N) (s t : Fin 4) (a d : Fin 3) :
    periodicHopping (seamAt b) i (x,s,a) (y,t,d) =
    if (x + unitStep i,s,a) = (y,t,d) then signAt b x i a else 0 := by
  by_cases e : x+unitStep i = y
  · by_cases u : s = t
    · by_cases v : a = d <;> simp [periodicHopping,diagonal,Matrix.one_apply,e,u,v]
    simp [periodicHopping,Matrix.one_apply,e,u]
  simp [periodicHopping,e]

theorem forward (v : Component N → ℂ) (x : Lattice N) (s : Fin 4) (a : Fin 3) :
    (periodicHopping (seamAt b) i *ᵥ v) (x,s,a) =
    signAt b x i a * v (x+unitStep i,s,a) := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (x+unitStep i,s,a)]
  · simp [row]
  · rintro ⟨y,t,d⟩ _ hn
    rw [row,if_neg hn.symm,zero_mul]
  simp

theorem backward (v : Component N → ℂ) (x : Lattice N) (s : Fin 4) (a : Fin 3) :
    (star (periodicHopping (seamAt b) i) *ᵥ v) (x,s,a) =
    signAt b (x-unitStep i) i a * v (x-unitStep i,s,a) := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (x-unitStep i,s,a)]
  · rw [Matrix.star_apply,row,sub_add_cancel,if_pos rfl,real_sign]
  · rintro ⟨y,t,d⟩ _ hn
    have e : (y+unitStep i,t,d) ≠ (x,s,a) := by
      intro h
      simp only [Prod.mk.injEq] at h
      exact hn (Prod.ext (eq_sub_iff_add_eq.mpr h.1) (congrArg₂ Prod.mk h.2.1 h.2.2))
    rw [Matrix.star_apply,row,if_neg e,star_zero,zero_mul]
  simp

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.row
#print axioms TargetMagneticSupport.forward
#print axioms TargetMagneticSupport.backward
