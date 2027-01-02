import YM.CF.Sedge.Pause

/-! # The occupied line under a unitary change of one-particle coordinates

Reindex the columns first, then use second quantization on a single
ordered space. The reindexing acts on exterior powers with their signs. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra

variable {n m : Type*} [LinearOrder n] [LinearOrder m] [Fintype n] [Fintype m]
variable (e : n ≃ m) (V : Matrix m n ℂ) (hV : V * Vᴴ = 1)

def rotate (e : n ≃ m) (V : Matrix m n ℂ) (hV : V * Vᴴ = 1) : UNI m := by
  have h : V.submatrix id e.symm * star (V.submatrix id e.symm) = 1 := by
    rw [star_eq_conjTranspose,conjTranspose_submatrix,submatrix_mul_equiv,
      submatrix_id_id,hV]
  exact ⟨_,mul_eq_one_comm.mp h,h⟩

def transport (e : n ≃ m) (V : Matrix m n ℂ) (hV : V * Vᴴ = 1) (x : Wave n) : Wave m :=
  acts (quantU (rotate e V hV)).val (cartsL e x)

include hV

theorem transport_inner (x y : Wave n) :
    inner ℂ (transport e V hV x) (transport e V hV y) = inner ℂ x y := by
  rw [transport,transport,act_unit_inner]
  exact sigh _ _ (shelfG e) x y

theorem transport_filled {P J : Op n} (hP : IsStarProjection P) (hs : Jᵀ = -J) :
    transport e V hV (filled P J) = filled (V * P * Vᴴ) (V * J * Vᵀ) := by
  rw [transport,← relabelF e hs hP,← filled_twist,twist_formula,congrC,portW,portW]
  change filled (V.submatrix id e.symm * _ * star (V.submatrix id e.symm))
    (V.submatrix id e.symm * _ * (V.submatrix id e.symm)ᵀ) = _
  rw [star_eq_conjTranspose,conjTranspose_submatrix,transpose_submatrix,
    submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id,
    submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

end
end Paper.Occupied
