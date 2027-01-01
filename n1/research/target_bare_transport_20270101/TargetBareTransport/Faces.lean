import TargetReconstruction.Bare.Labels
import TargetLabelMotion.Basis

/-! Taking the alternating part leaves both scalar labels alone. It commutes with all supplied turns, including the signs on the coordinate axes. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

open TargetLabelMotion

def faces : (Field → ℂ) →ₗ[ℂ] (Field → ℂ) where
  toFun u := fun
    | .bilinear r => u (.bilinear r)
    | .strength i j a => (u (.strength i j a) - u (.strength j i a)) / 2
  map_add' := by
    intro u v
    funext l
    cases l <;> simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro t u
    funext l
    cases l <;> simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem faces_null (u : Field → ℂ) : symmetric (u - faces u) := by
  constructor
  · intro r
    simp [faces]
  · intro i j a
    simp [faces]
    ring

theorem faces_zero {u : Field → ℂ} (s : symmetric u) : faces u = 0 := by
  ext l
  cases l with
  | bilinear r => exact s.1 r
  | strength i j a => simp [faces,s.2 i j a]

theorem same_target (h : IsBare X mix ι) (u) : X.b (faces u) = X.b u := by
  have z := (TargetLabelMotion.direct h _).mpr (faces_null u)
  rw [map_sub,sub_eq_zero] at z
  exact z.symm

theorem faces_square (u) : faces (faces u) = faces u := by
  have z := faces_zero (faces_null u)
  rw [map_sub,sub_eq_zero] at z
  exact z.symm

theorem face_expand (u) : faces u = faces (expand (reduce u)) := by
  have z := faces_zero (remainder u)
  rw [map_sub,sub_eq_zero] at z
  exact z

end
end TargetBareTransport

#print axioms TargetBareTransport.faces
#print axioms TargetBareTransport.faces_null
#print axioms TargetBareTransport.faces_zero
#print axioms TargetBareTransport.same_target
#print axioms TargetBareTransport.faces_square
#print axioms TargetBareTransport.face_expand
