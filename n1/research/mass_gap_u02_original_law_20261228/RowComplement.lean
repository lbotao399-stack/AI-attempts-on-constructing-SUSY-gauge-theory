import XuGap.SourceSurjection
import XuGap.SourceCoordinates

/-!
# Coordinates for the common kernel of the occupied rows

The filled columns lie in the exact annihilator of the tests. No
coordinate of the physical field is assumed to be a preferred minor.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {I K J : Type*} [Fintype I] [Fintype J]

def isKernelBasis (B : Matrix K I ℂ) (D : Matrix I J ℂ) : Prop :=
  Function.Injective D.mulVec ∧ ∀ v, B *ᵥ v = 0 ↔ ∃ w, D *ᵥ w = v

omit [Fintype I] in
theorem representedMatrix [DecidableEq J] (L : (J → ℂ) →ₗ[ℂ] (I → ℂ)) (v : J → ℂ) :
    (LinearMap.toMatrix' L) *ᵥ v = L v := by
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']

theorem isKernelBasis_exists [DecidableEq J] (B : Matrix K I ℂ)
    (hc : finrank ℂ (LinearMap.ker B.mulVecLin) = Fintype.card J) :
    ∃ D : Matrix I J ℂ, isKernelBasis B D := by
  let V := LinearMap.ker B.mulVecLin
  let T := LinearEquiv.ofFinrankEq (R := ℂ) (J → ℂ) V ((finrank_pi ℂ).trans hc.symm)
  let L := V.subtype.comp T.toLinearMap
  refine ⟨LinearMap.toMatrix' L,?_,?_⟩
  · intro x y h
    change (LinearMap.toMatrix' L) *ᵥ x = (LinearMap.toMatrix' L) *ᵥ y at h
    rw [representedMatrix,representedMatrix] at h
    exact T.injective (Subtype.ext h)
  intro v
  constructor
  · intro hv
    let w : V := ⟨v,hv⟩
    refine ⟨T.symm w,?_⟩
    rw [representedMatrix]
    exact congrArg Subtype.val (T.apply_symm_apply w)
  · rintro ⟨w,rfl⟩
    rw [representedMatrix]
    exact (T w).property

theorem isKernelBasis_zero {B : Matrix K I ℂ} {D : Matrix I J ℂ} (hd : isKernelBasis B D) :
    B * D = 0 := by
  classical
  ext i j
  have h := (hd.2 (D *ᵥ Pi.single j 1)).mpr ⟨_,rfl⟩
  rw [mulVec_mulVec,mulVec_single_one] at h
  exact congrFun h i

variable [Fintype K]

theorem rowComplement_dim (B : Matrix K I ℂ) (hb : Function.Surjective B.mulVec)
    (hc : Fintype.card K + Fintype.card J = Fintype.card I) :
    finrank ℂ (LinearMap.ker B.mulVecLin) = Fintype.card J := by
  have he := B.mulVecLin.finrank_range_add_finrank_ker
  have ht : LinearMap.range B.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hb
  rw [ht,finrank_top,finrank_pi,finrank_pi] at he
  exact Nat.add_left_cancel (he.trans hc.symm)

theorem rowComplement_exists [DecidableEq J] (B : Matrix K I ℂ)
    (hb : Function.Surjective B.mulVec) (e : (K ⊕ J) ≃ I) :
    ∃ D : Matrix I J ℂ, isKernelBasis B D := by
  apply isKernelBasis_exists B (rowComplement_dim B hb _)
  rw [← Fintype.card_sum,Fintype.card_congr e]

end XuGap

#print axioms XuGap.representedMatrix
#print axioms XuGap.isKernelBasis_exists
#print axioms XuGap.isKernelBasis_zero
#print axioms XuGap.rowComplement_dim
#print axioms XuGap.rowComplement_exists
