import XuGap.ActualU2ComplementPf
import Mathlib.LinearAlgebra.Matrix.Permutation
namespace XuGap.ActualU2CoordinateSaturation
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2ComplementPf ActualU2OrderedSourceCongruence
def coordinateRows (k r:ℕ) (π:Equiv.Perm (Fin (Nslots k r))) : Fin k→Fin (Nslots k r)→ℂ :=
  fun j=>Pi.single (π (splitSlots k r (.inl j))) 1
theorem actual_coordinate_saturated_word (k r:ℕ)
    (A:Matrix (Fin (Nslots k r)) (Fin (Nslots k r)) ℂ) (π:Equiv.Perm (Fin (Nslots k r))) :
    orderedWord (Nslots k r) k A (coordinateRows k r π) =
      ((sign π:ℤ):ℂ)*pfaffianOrdered (r*2) (tailMatrix (A.submatrix π π)) := by
  let T:Matrix (Fin (Nslots k r)) (Fin (Nslots k r)) ℂ := (π⁻¹).permMatrix ℂ
  have hdet:T.det=((sign π:ℤ):ℂ) := by
    unfold T
    rw [Matrix.det_permutation,map_inv]
    -- sign inverse equals sign
    rw [Int.units_inv_eq_self]
  have he : Tᵀ*A*T=A.submatrix π π := by
    unfold T
    rw [Matrix.transpose_permMatrix,inv_inv,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have hf : (fun j=>coordinateRows k r π j ᵥ* T)=prefixRows k r := by
    funext j z
    simp [coordinateRows,prefixRows,Matrix.vecMul,T,PEquiv.toMatrix_apply,Pi.single_apply,ite_mul,eq_comm]
  have hword:=actual_orderedWord_congr k r A T (coordinateRows k r π)
  rw [he,hf,hdet,prefix_word_complement_pf] at hword
  have hs : (((sign π:ℤ):ℂ))*(((sign π:ℤ):ℂ))=1 := by
    have h : ((sign π:ℤ)*(sign π:ℤ))=1 := by rw [←Units.val_mul,Int.units_mul_self]; rfl
    exact_mod_cast h
  have hh:=congrArg (fun x:ℂ=>((sign π:ℤ):ℂ)*x) hword
  change ((sign π:ℤ):ℂ)*pfaffianOrdered (r*2) (tailMatrix (A.submatrix π π))=
    ((sign π:ℤ):ℂ)*(((sign π:ℤ):ℂ)*orderedWord (Nslots k r) k A (coordinateRows k r π)) at hh
  rw [←mul_assoc,hs,one_mul] at hh
  exact hh.symm
#print axioms actual_coordinate_saturated_word
end
end XuGap.ActualU2CoordinateSaturation
