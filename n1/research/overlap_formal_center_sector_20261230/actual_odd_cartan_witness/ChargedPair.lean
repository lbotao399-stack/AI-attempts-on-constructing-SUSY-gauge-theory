import CartanSplit
import Kramers
import Chiral

/-! The Majorana bilinear form pairs the two charged lines.
Transpose duality gives equal spectral multiplicities and, separately,
equal dimensions at each chirality in the zero-mode subspaces. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

section Duality
variable {J : Type} [Fintype J] [DecidableEq J]

theorem charged_dual_ker (D E C : Op J) (u : C ∈ unitary (Op J))
    (h : Dᵀ * C = C * E) :
    Module.finrank ℂ D.mulVecLin.ker = Module.finrank ℂ E.mulVecLin.ker := by
  have hdet : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U:=⟨C,u⟩))
  have eq := congrArg Matrix.rank h
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, Matrix.rank_transpose] at eq
  have d := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have e := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
  rw [← Matrix.rank,eq] at d
  rw [← Matrix.rank] at e
  exact Nat.add_left_cancel (d.trans e.symm)

theorem charged_dual_charpoly (D E C : Op J) (u : C ∈ unitary (Op J))
    (h : Dᵀ * C = C * E) : D.charpoly = E.charpoly := by
  calc
    _ = (Dᵀ * C * star C).charpoly := by rw [mul_assoc,u.2,mul_one,Matrix.charpoly_transpose]
    _ = (star C * (C * E)).charpoly := by rw [h,Matrix.charpoly_mul_comm]
    _ = _ := by rw [← mul_assoc,u.1,one_mul]

theorem charged_dual_shift (D E C : Op J) (h : Dᵀ * C = C * E) (a : ℂ) :
    (D - a • 1)ᵀ * C = C * (E - a • 1) := by
  rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,sub_mul,mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,h]

theorem charged_dual_gram (D E C : Op J) (u : C ∈ unitary (Op J))
    (h : Dᵀ * C = C * E) (n : star E * E = E * star E) :
    (star D * D)ᵀ * C = C * (star E * E) := by
  have hs := congrArg star h
  have t : star Dᵀ = (star D)ᵀ := by ext; rfl
  rw [star_mul,star_mul,t] at hs
  have hd := congrArg (fun M => C * M * C) hs
  rw [← mul_assoc,u.2,one_mul,mul_assoc,mul_assoc,u.1,mul_one] at hd
  rw [Matrix.transpose_mul,mul_assoc,hd,← mul_assoc,h,mul_assoc,← n]

end Duality

variable {N : Side}

/-- Spin and site part of the cross-pairing in the charged basis. -/
def lineCharge (N : Side) : Op (LineSite N) :=
  -(spin N (Fin 1) (spinJ * grading))

theorem line_charge_unitary (N : Side) : lineCharge N ∈ unitary (Op (LineSite N)) := by
  have g : grading ∈ unitary (Op SpinIdx) := by
    constructor <;> rw [gradingAdj.star_eq,gradingOne]
  have m := Matrix.kronecker_mem_unitary ((unitary _).mul_mem spinJ_unitary g)
    (unitary (Op (Fin 1))).one_mem
  have a := Matrix.kronecker_mem_unitary (unitary (Op (Site N))).one_mem m
  rw [lineCharge,spin,jump_replicate]
  constructor
  · rw [star_neg,neg_mul_neg]
    exact a.1
  rw [star_neg,neg_mul_neg]
  exact a.2

theorem line_charge_grading (N : Side) :
    (spin N (Fin 1) grading)ᵀ * lineCharge N = lineCharge N * spin N (Fin 1) grading := by
  have e : gradingᵀ * (spinJ * grading) = (spinJ * grading) * grading := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [Matrix.mul_apply,SpinIdx,Fin.sum_univ_succ,spinJ,grading]
  simp only [lineCharge,spin,jump_replicate,transpose_kron,Matrix.transpose_one,
    op_kron_mul,one_mul,mul_neg,neg_mul,e]

theorem charged_cross (N : Side) :
    (lineEmbed N (0,0))ᵀ * lineEmbed N (0,1) = 1 := by
  have e : ∑ i, cartanW.val i (0,0) * cartanW.val i (0,1) = 1 := by
    have h := congrArg (fun M : Op Slot => M (0,0) (0,1)) cartan_bilinear
    simpa [Matrix.mul_apply, cartanPair] using h
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  have ab : a = b := Subsingleton.elim _ _
  subst b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, lineEmbed, ite_mul, mul_ite,
    Matrix.one_apply,e]
  split_ifs <;> grind

theorem line_charge_cross (N : Side) :
    (lineEmbed N (0,0))ᵀ * realCharge N * lineEmbed N (0,1) = lineCharge N := by
  have e : realCharge N = -(spin N Slot (spinJ * grading)) := by
    rw [realCharge,spin,jump_replicate]
  rw [e,Matrix.mul_assoc,Matrix.neg_mul,line_spin,Matrix.mul_neg,
    ← Matrix.mul_assoc,charged_cross,Matrix.one_mul,lineCharge]

variable (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60))

include cap in
theorem charged_dual :
    (lineFrame φ (0,0)).overlapᵀ * lineCharge N =
      lineCharge N * (lineFrame φ (0,1)).overlap := by
  have h := congrArg Matrix.transpose (line_overlap φ cap (0,0))
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at h
  rw [← line_charge_cross,← Matrix.mul_assoc,← Matrix.mul_assoc,← h,
    Matrix.mul_assoc _ _ (realCharge N),kramers_selfdual _ cap,
    Matrix.mul_assoc,Matrix.mul_assoc,line_overlap φ cap (0,1)]
  simp only [Matrix.mul_assoc]

include cap in
theorem charged_dim_eq : lineDim φ (0,0) = lineDim φ (0,1) :=
  charged_dual_ker _ _ _ (line_charge_unitary N) (charged_dual φ cap)

include cap in
theorem charged_charpoly_eq :
    (lineFrame φ (0,0)).overlap.charpoly = (lineFrame φ (0,1)).overlap.charpoly :=
  charged_dual_charpoly _ _ _ (line_charge_unitary N) (charged_dual φ cap)

include cap in
theorem charged_mode_eq (a : ℂ) :
    Module.finrank ℂ ((lineFrame φ (0,0)).overlap - a • 1).mulVecLin.ker =
      Module.finrank ℂ ((lineFrame φ (0,1)).overlap - a • 1).mulVecLin.ker :=
  charged_dual_ker _ _ _ (line_charge_unitary N)
    (charged_dual_shift _ _ _ (charged_dual φ cap) a)

#print axioms charged_dual_ker
#print axioms charged_dual_charpoly
#print axioms charged_dual_shift
#print axioms charged_dual_gram
#print axioms line_charge_unitary
#print axioms line_charge_grading
#print axioms charged_cross
#print axioms line_charge_cross
#print axioms charged_dual
#print axioms charged_dim_eq
#print axioms charged_charpoly_eq
#print axioms charged_mode_eq
end Actual1655.EvenFlux
