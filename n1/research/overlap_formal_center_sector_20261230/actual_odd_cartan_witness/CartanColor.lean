import ZRotDef

/-! Charged and neutral colour lines in the Pauli frame. The angle is the
fundamental half-angle. All four fermion seams stay outside the gauge links. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat Complex
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

/-- Columns (x + iy)/√2, (x − iy)/√2, z in Pauli coordinates. -/
def cartanCols : Op Sheet :=
  !![rt/2,rt/2,0; I*rt/2,-I*rt/2,0; 0,0,1]

theorem cartan_cols_unitary : cartanCols ∈ unitary (Op Sheet) := by
  have p : rt ^ 2 = 2 := by rw [sq,rt_sq]
  have h : (starRingEnd ℂ) rt = rt := rt_star
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanCols,Sheet,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.star_apply,h] <;>
    ring_nf <;> simp [I_sq,p,Complex.conj_ofNat]

def cartanW : UNI Slot :=
  ⟨(1 : Op (Fin 1)) ⊗ₖ cartanCols,
    Matrix.kronecker_mem_unitary (unitary _).one_mem cartan_cols_unitary⟩

def cartanPhase (s : ℝ) (c : Slot) : ℂ :=
  ![Complex.exp (-(2:ℂ)*s*I), Complex.exp ((2:ℂ)*s*I), 1] c.2

theorem cartanPhase_zero (s : ℝ) : cartanPhase s (0,2) = 1 := rfl

theorem cartanPhase_conj (s : ℝ) :
    star (cartanPhase s (0,0)) = cartanPhase s (0,1) := by
  simp [cartanPhase, Complex.conj_ofNat, ← Complex.exp_conj]

theorem cartan_unit (s : ℝ) (c : Slot) :
    cartanPhase s c * star (cartanPhase s c) = 1 := by
  rcases c with ⟨i,j⟩
  fin_cases j <;>
    simp [cartanPhase, Complex.conj_ofNat, ← Complex.exp_conj, ← Complex.exp_add]

theorem cartanPhase_abs (s : ℝ) (c : Slot) : ‖cartanPhase s c‖ = 1 := by
  rcases c with ⟨i,j⟩
  fin_cases j <;> simp [cartanPhase, Complex.norm_exp]

theorem cartan_cols_bridge :
    B * cartanCols = !![I,0,0; 0,0,-I; 0,-I,0] := by
  have p : rt ^ 2 = 2 := by rw [sq,rt_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanCols,B,Sheet,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [p]
  ring

theorem cartan_cols_phase (s : ℝ) :
    ad (zrot s) * cartanCols =
      cartanCols * Matrix.diagonal (fun j : Sheet => cartanPhase s (0,j)) := by
  have h : each (fund (zrot s)) * (B * cartanCols) =
      B * cartanCols * Matrix.diagonal (fun j : Sheet => cartanPhase s (0,j)) := by
    rw [cartan_cols_bridge,zrot_fund]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [each,Sheet,Matrix.mul_apply,Fin.sum_univ_succ,cartanPhase,
        ← Complex.exp_add,two_mul,add_mul] <;> exact mul_comm _ _
  rw [ad_eq,mul_assoc,mul_assoc,h,← mul_assoc,← mul_assoc,
    show star B * B = 1 from B_unitary.1,one_mul]

theorem cartan_matrix (s : ℝ) :
    (rotateMatter axes (zrot s)).val * cartanW.val =
      cartanW.val * Matrix.diagonal (cartanPhase s) := by
  have e : Matrix.diagonal (cartanPhase s) =
      (1 : Op (Fin 1)) ⊗ₖ Matrix.diagonal (fun j : Sheet => cartanPhase s (0,j)) := by
    ext ⟨k,i⟩ ⟨m,j⟩
    have h : k = m := Subsingleton.elim _ _
    subst m
    simp [Matrix.diagonal_apply,cartanPhase]
  rw [e,axes_matter]
  simp only [cartanW, op_kron_mul,cartan_cols_phase]

theorem cartan_eigen (s : ℝ) (c d : Slot) :
    ∑ j, (rotateMatter axes (zrot s)).val d j * cartanW.val j c =
      cartanW.val d c * cartanPhase s c := by
  rw [← Matrix.mul_apply,cartan_matrix,Matrix.mul_diagonal]

theorem cartan_diag (s : ℝ) :
    star cartanW.val * (rotateMatter axes (zrot s)).val * cartanW.val =
      Matrix.diagonal (cartanPhase s) := by
  rw [mul_assoc,cartan_matrix,← mul_assoc,
    show star cartanW.val * cartanW.val = 1 from cartanW.property.1,one_mul]

/-- The columns are complex. Their bilinear Gram matrix interchanges
the two charged lines and fixes the neutral line. -/
def cartanPair : Op Sheet :=
  !![0,1,0; 1,0,0; 0,0,1]

theorem cartan_cols_bilinear : cartanColsᵀ * cartanCols = cartanPair := by
  have p : rt ^ 2 = 2 := by rw [sq,rt_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanCols,cartanPair,Sheet,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [I_sq,p] <;> ring

theorem cartan_bilinear :
    cartanW.valᵀ * cartanW.val = (1 : Op (Fin 1)) ⊗ₖ cartanPair := by
  simp only [cartanW,transpose_kron, Matrix.transpose_one,op_kron_mul,
    one_mul,cartan_cols_bilinear]

theorem cartan_det : cartanW.val.det = -I := by
  have p : rt ^ 2 = 2 := by rw [sq,rt_sq]
  simp [cartanW, Matrix.det_kronecker]
  rw [Matrix.det_fin_three]
  simp [cartanCols]
  ring_nf
  rw [p]
  ring

theorem cartan_field_det (N : Side) : (fieldU N cartanW).val.det = 1 := by
  have p : (-I)^4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul, neg_sq, I_sq]; norm_num
  simp [fieldU,localU,Matrix.det_kronecker,cartan_det,SpinIdx,p]

theorem cartan_charge (N : Side) :
    (fieldU N cartanW).valᵀ * realCharge N * (fieldU N cartanW).val =
      -((1 : Op (Site N)) ⊗ₖ ((spinJ * grading) ⊗ₖ
        ((1 : Op (Fin 1)) ⊗ₖ cartanPair))) := by
  rw [realCharge,mul_neg,neg_mul]
  simp only [fieldU,localU,transpose_kron,Matrix.transpose_one,op_kron_mul,
    one_mul,mul_one,cartan_bilinear]

variable {N : Side}

/-- On a signed spin-colour hop, the AP factor multiplies all three lines. -/
theorem cartan_hop (φ : Edge (Site N) → ℝ) (i : Axis) (x : Site N) :
    star (localU cartanW).val *
      hop (rotateMatter axes) (fun e => zrot (φ e)) (anticut N) i x *
      (localU cartanW).val =
    seam (anticut N) x i • ((1 : Op SpinIdx) ⊗ₖ Matrix.diagonal (cartanPhase (φ (x,i)))) := by
  rw [hop, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  simp only [localU,color,op_star_kron,op_kron_mul,star_one,one_mul,cartan_diag]

theorem cartan_shift (φ : Edge (Site N) → ℝ) (i : Axis) :
    star (fieldU N cartanW).val *
      (rotated axes (N:=N) (fun e => zrot (φ e))).T i *
      (fieldU N cartanW).val =
    jump (advance i) (fun x => seam (anticut N) x i •
      ((1 : Op SpinIdx) ⊗ₖ Matrix.diagonal (cartanPhase (φ (x,i))))) := by
  change _ * shift (rotateMatter axes) (fun e => zrot (φ e)) (anticut N) i * _ = _
  rw [field_jump]
  simp only [shift,jump_star,Equiv.refl_symm,jump_mul,Equiv.refl_trans,
    Equiv.trans_refl,Equiv.refl_apply,cartan_hop]

#print axioms cartan_cols_unitary
#print axioms cartanPhase_zero
#print axioms cartanPhase_conj
#print axioms cartan_unit
#print axioms cartanPhase_abs
#print axioms cartan_cols_bridge
#print axioms cartan_cols_phase
#print axioms cartan_matrix
#print axioms cartan_eigen
#print axioms cartan_diag
#print axioms cartan_cols_bilinear
#print axioms cartan_bilinear
#print axioms cartan_det
#print axioms cartan_field_det
#print axioms cartan_charge
#print axioms cartan_hop
#print axioms cartan_shift
end Actual1655.EvenFlux
