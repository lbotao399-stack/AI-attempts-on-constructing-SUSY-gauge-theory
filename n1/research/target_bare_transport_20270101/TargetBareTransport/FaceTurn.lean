import TargetBareTransport.Faces

/-! A reference on alternating faces is again equivariant for the original integer turns. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

theorem along_face (i j a) : faces (Pi.single (.strength i j a) 1) =
    (2 : ℂ)⁻¹ • ((Pi.single (.strength i j a) 1 : Field → ℂ) - Pi.single (.strength j i a) 1) := by
  funext l
  cases l with
  | bilinear => simp [faces]
  | strength r s b =>
    simp [faces,Pi.single_apply,div_eq_inv_mul,and_left_comm]

theorem along_charge (a) : faces (Pi.single (.bilinear a) 1) = Pi.single (.bilinear a) 1 := by
  funext l
  cases l <;> simp [faces,Pi.single_apply]

theorem commute (A B : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    faces.comp (labelTurn A B M) = (labelTurn A B M).comp faces := by
  apply (Pi.basisFun ℂ Field).ext
  intro l
  rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  cases l with
  | bilinear b =>
    rw [along_charge]
    funext t
    cases t <;> simp [faces,BareLabels.turn_single,BareLabels.entry]
  | strength i j a =>
    rw [along_face,map_smul,map_sub]
    funext t
    cases t <;> simp [faces,BareLabels.turn_single,BareLabels.entry]
    ring

theorem projected {ref : (Field → ℂ) →ₗ[ℂ] Bare} (h : Equivariant ref) :
    Equivariant (ref.comp faces) := by
  intro A B M a t u
  have e := DFunLike.congr_fun (commute A B M) u
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at e
  rw [LinearMap.comp_apply,LinearMap.comp_apply,e]
  exact h A B M a t (faces u)

end
end TargetBareTransport

#print axioms TargetBareTransport.along_face
#print axioms TargetBareTransport.along_charge
#print axioms TargetBareTransport.commute
#print axioms TargetBareTransport.projected
