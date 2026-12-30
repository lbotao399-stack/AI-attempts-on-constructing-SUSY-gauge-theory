import ColorLine
import OrthogonalLines

/-! Site-by-site decomposition into two charged and one neutral Wilson frame. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def lineEmbed (N : Side) (c : Slot) : Matrix (Model N) (LineSite N) ℂ :=
  Matrix.of fun r s => if r.1 = s.1 then
    if r.2.1 = s.2.1 then cartanW.val r.2.2 c else 0
    else 0

theorem line_unit (N : Side) (c d : Slot) :
    (lineEmbed N c)ᴴ * lineEmbed N d = if c = d then 1 else 0 := by
  have h : ∑ i, star (cartanW.val i c) * cartanW.val i d = if c = d then 1 else 0 := by
    have a := congrArg (fun M : Op Slot => M c d) cartanW.property.1
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using a
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  have e : a = b := Subsingleton.elim _ _
  subst b
  simp [Fintype.sum_prod_type] at h
  simp [Matrix.mul_apply,Fintype.sum_prod_type,lineEmbed,ite_mul,mul_ite,apply_ite star,h]
  by_cases same : c = d <;> simp [same,Matrix.one_apply]
  split_ifs <;> grind

theorem line_total (N : Side) :
    ∑ c, lineEmbed N c * (lineEmbed N c)ᴴ = 1 := by
  have h (a b : Slot) : ∑ i, cartanW.val a i * star (cartanW.val b i) =
      if a = b then 1 else 0 := by
    have q := congrArg (fun M : Op Slot => M a b) cartanW.property.2
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using q
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  specialize h a b
  simp [Fintype.sum_prod_type] at h
  simp [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,lineEmbed,ite_mul,mul_ite,
    apply_ite star,Matrix.one_apply,h]
  split_ifs <;> grind

theorem line_spin (N : Side) (c : Slot) (H : Op SpinIdx) :
    spin N Slot H * lineEmbed N c = lineEmbed N c * spin N (Fin 1) H := by
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  rw [spin,rowBlock,Matrix.mul_apply]
  simp [Fintype.sum_prod_type,lineEmbed,ite_mul,mul_ite,Matrix.one_apply,spin,jump,
    show b = 0 from Subsingleton.elim _ _,mul_comm]

theorem line_shift (φ : Edge (Site N) → ℝ) (c : Slot) (i : Axis) :
    (rotated axes (N:=N) (fun e => zrot (φ e))).T i * lineEmbed N c =
      lineEmbed N c * (lineFrame φ c).T i := by
  change shift (rotateMatter axes) (fun e => zrot (φ e)) (anticut N) i * lineEmbed N c =
    lineEmbed N c * shift (MonoidHom.id (UNI (Fin 1))) (lineLinks φ c) (anticut N) i
  ext ⟨x,j,a⟩ ⟨y,k,b⟩
  rw [shift,rowBlock,Matrix.mul_apply]
  simp [hop,color,Fintype.sum_prod_type,lineEmbed,ite_mul,mul_ite,Matrix.one_apply,shift,jump,
    lineLinks,lineLink,show b = 0 from Subsingleton.elim _ _]
  rw [Finset.sum_eq_single x]
  · have e := cartan_eigen (φ (x,i)) c a
    simp [Fintype.sum_prod_type] at e
    simp only [if_true,mul_assoc (seam _ _ _),← Finset.mul_sum,e]
    split_ifs <;> ring
  · intro z _ ne
    simp [ne.symm]
  simp

theorem line_H (φ : Edge (Site N) → ℝ) (c : Slot) :
    (rotated axes (N:=N) (fun e => zrot (φ e))).H * lineEmbed N c =
      lineEmbed N c * (lineFrame φ c).H :=
  across_kernel _ _ _ (line_shift φ c) (fun i => line_spin N c (gammaOp i))
    (line_spin N c grading)

theorem line_safe (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    Safe (lineFrame φ c).H :=
  restrict_safe _ _ (lineEmbed N c) (pauli_safe _ cap)
    ((line_unit N c c).trans (if_pos rfl)) (line_H φ c)

theorem line_overlap (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    (rotated axes (N:=N) (fun e => zrot (φ e))).overlap * lineEmbed N c =
      lineEmbed N c * (lineFrame φ c).overlap :=
  across_overlap _ _ _ (pauli_safe _ cap) (line_safe φ cap c) (line_H φ c)
    (line_spin N c grading)

theorem line_read (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    (lineFrame φ c).overlap * (lineEmbed N c)ᴴ =
      (lineEmbed N c)ᴴ * (rotated axes (N:=N) (fun e => zrot (φ e))).overlap :=
  read_overlap _ _ _ (pauli_safe _ cap) (line_safe φ cap c) (line_H φ c)
    (line_spin N c grading)

theorem cartan_total_dim (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) :
    kernelDim (N:=N) (fun e => zrot (φ e)) 0 =
      lineDim φ (0,0) + lineDim φ (0,1) + lineDim φ (0,2) := by
  rw [kernelDim,zero_smul,sub_zero]
  have h := split_nullity _ (fun c => (lineFrame φ c).overlap) (lineEmbed N)
    (line_unit N) (line_total N) (line_overlap φ cap) (line_read φ cap)
  rw [h,Fintype.sum_prod_type,Fintype.sum_subsingleton _ 0,Fin.sum_univ_three]
  rfl

#print axioms line_unit
#print axioms line_total
#print axioms line_spin
#print axioms line_shift
#print axioms line_H
#print axioms line_safe
#print axioms line_overlap
#print axioms line_read
#print axioms cartan_total_dim
end Actual1655.EvenFlux
