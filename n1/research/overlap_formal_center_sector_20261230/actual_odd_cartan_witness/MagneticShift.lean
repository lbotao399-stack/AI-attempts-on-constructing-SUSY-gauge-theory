import CartanTransport

/-! Magnetic translations on the actual signed line frame. The two AP
seams on each route match, including at a double wrap. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem cartan_phase_add (s t : ℝ) (c : Slot) :
    cartanPhase (s+t) c = cartanPhase s c * cartanPhase t c := by
  rcases c with ⟨k,j⟩
  fin_cases j <;> simp [cartanPhase,← Complex.exp_add] <;> congr 1 <;> ring

theorem magnetic_phase (l : Label) (α : Axis → ℝ) (x : Site N) (i j : Axis) (c : Slot) :
    cartanPhase (angle l α (x,i)) c * cartanPhase (angle l α (x+step i,j)) c =
      cartanPhase (strength N * (fluxM l i j : ℝ)) c *
      (cartanPhase (angle l α (x,j)) c * cartanPhase (angle l α (x+step j,i)) c) := by
  have h := corrected_matter (sheets (form l)) (magnetic N l α) x i j
  rw [magnetic_corrected,magnetic_square] at h
  have hd : Matrix.diagonal (cartanPhase (strength N * (fluxM l i j : ℝ))) =
      Matrix.diagonal (cartanPhase (curl (angle l α) x i j)) := by
    rw [← cartan_diag,← cartan_diag,rotate_entry,rotate_entry,h]
  have e := congrArg (fun M : Op Slot => M c c) hd
  simp only [Matrix.diagonal_apply_eq] at e
  rw [e,← cartan_phase_add,← cartan_phase_add,← cartan_phase_add,curl,sub_add_cancel]

theorem magnetic_shift (N : Side) (l : Label) (α : Axis → ℝ) (c : Slot) (i j : Axis) :
    let T := (lineFrame (N:=N) (angle l α) c).T
    T i * T j = cartanPhase (strength N * (fluxM l i j : ℝ)) c • (T j * T i) := by
  let H := hop (MonoidHom.id (UNI (Fin 1))) (lineLinks (angle l α) c) (anticut N)
  have el (p : Axis) (x : Site N) :
      H p x = (seam (anticut N) x p * cartanPhase (angle l α (x,p)) c) • 1 := by
    simp only [H,hop,color,MonoidHom.id_apply,lineLinks,lineLink,op_kron_smul,
      Matrix.one_kronecker_one,smul_smul]
  have tr : (advance (N:=N) i).trans (advance j) = (advance j).trans (advance i) := by
    apply Equiv.ext
    intro x
    exact add_right_comm x (step i) (step j)
  change jump (advance i) (H i) * jump (advance j) (H j) =
    _ • (jump (advance j) (H j) * jump (advance i) (H i))
  rw [jump_mul,jump_mul,tr,← jump_smul]
  congr 1
  funext x
  have s : seam (anticut N) (x+step i) j * seam (anticut N) x i =
      seam (anticut N) (x+step j) i * seam (anticut N) x j := by
    by_cases h : i = j
    · rw [h]
    simp [seam,h,Ne.symm h,mul_comm]
  simp only [Pi.smul_apply,el,advance,Equiv.coe_fn_mk,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,one_mul,smul_smul]
  congr 1
  rw [mul_mul_mul_comm, mul_comm (cartanPhase (angle l α (x+step i,j)) c),s,magnetic_phase]
  ring

theorem cartan_phase_chord (s : ℝ) (c : Slot) : ‖cartanPhase s c - 1‖ ≤ 2 * |s| := by
  have h (k : F) := (norm_entry (1 - fund (zrot (2*s))) k k).trans (zrot_chord _)
  rw [norm_sub_rev]
  rcases c with ⟨k,j⟩
  fin_cases j
  · simpa [cartanPhase,zrot_fund,abs_mul] using h 0
  · simpa [cartanPhase,zrot_fund,abs_mul] using h 1
  simp [cartanPhase]

theorem magnetic_commutator (N : Side) (l : Label) (α : Axis → ℝ) (c : Slot) (i j : Axis) :
    let T := (lineFrame (N:=N) (angle l α) c).T
    ‖T i * T j - T j * T i‖ =
      ‖cartanPhase (strength N * (fluxM l i j : ℝ)) c - 1‖ ∧
    ‖T i * T j - T j * T i‖ ≤ 2 * strength N := by
  let W := lineFrame (N:=N) (angle l α) c
  have h : ‖W.T j * W.T i‖ = 1 :=
    CStarRing.norm_of_mem_unitary ((unitary _).mul_mem (W.shiftU j) (W.shiftU i))
  have diff (a : ℂ) (X : Op (LineSite N)) : a • X - X = (a - 1) • X := by
    rw [sub_smul,one_smul]
  dsimp only
  rw [magnetic_shift N l α c i j,diff,norm_smul,h,mul_one]
  exact ⟨rfl,(cartan_phase_chord _ _).trans
    (mul_le_mul_of_nonneg_left (face_angle_le _ _ _ _) (by norm_num))⟩

#print axioms cartan_phase_add
#print axioms magnetic_phase
#print axioms magnetic_shift
#print axioms cartan_phase_chord
#print axioms magnetic_commutator
end Actual1655.EvenFlux
