import TwoRows

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000

variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  [Module ℝ E] [Module ℝ F] [Module ℝ G]

/-- Conjugate the full identity, before separating the bare insertion and contact. -/
def transport (u : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E) : F →ₗ[ℝ] F :=
  (u.toLinearMap.comp A).comp u.symm.toLinearMap

theorem transport_apply (u : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E) (x : E) :
    transport u A (u x) = u (A x) := by
  simp [transport]

theorem transport_trans (u : E ≃ₗ[ℝ] F) (v : F ≃ₗ[ℝ] G) (A : E →ₗ[ℝ] E) :
    transport v (transport u A) = transport (u.trans v) A := by
  ext x
  simp [transport]

def contact (u : E ≃ₗ[ℝ] F) (X C : E →ₗ[ℝ] E) (Y : F →ₗ[ℝ] F) :=
  Y - transport u (X-C)

theorem contact_ward (u : E ≃ₗ[ℝ] F) (X C : E →ₗ[ℝ] E) (Y : F →ₗ[ℝ] F)
    (x : E) (h : X x = C x) :
    Y (u x) = contact u X C Y (u x) := by
  rw [contact, LinearMap.sub_apply, transport_apply, LinearMap.sub_apply, h, sub_self,
      map_zero, sub_zero]

theorem contact_trans (u : E ≃ₗ[ℝ] F) (v : F ≃ₗ[ℝ] G) (X C : E →ₗ[ℝ] E)
    (Y : F →ₗ[ℝ] F) (Z : G →ₗ[ℝ] G) :
    contact v Y (contact u X C Y) Z = contact (u.trans v) X C Z := by
  unfold contact
  rw [sub_sub_cancel, transport_trans]

theorem contact_rows (u : E ≃ₗ[ℝ] F) (X L X' G' : E →ₗ[ℝ] E) (Y Z : F →ₗ[ℝ] F)
    (a b : ℝ) :
    contact u (a • X+b • X') (a • L+b • G') (a • Y+b • Z) =
      a • contact u X L Y+b • contact u X' G' Z := by
  ext x
  simp [contact, transport, map_add, map_smul, map_sub, smul_sub]
  abel

/-- The number from changing the product includes the derivative on its inverse scalar. -/
def jetChange (u : E ≃ₗ[ℝ] F) (r : F →ₗ[ℝ] ℝ) (p : E × ℝ) : F × ℝ :=
  (u p.1, p.2 + r (u p.1))

theorem jetChange_trans (u : E ≃ₗ[ℝ] F) (v : F ≃ₗ[ℝ] G)
    (r : F →ₗ[ℝ] ℝ) (s : G →ₗ[ℝ] ℝ) (p : E × ℝ) :
    jetChange v s (jetChange u r p) =
      jetChange (u.trans v) (r.comp v.symm.toLinearMap + s) p := by
  simp [jetChange, add_assoc]

theorem jetChange_inv (u : E ≃ₗ[ℝ] F) (r : F →ₗ[ℝ] ℝ) (p : E × ℝ) :
    jetChange u.symm (-(r.comp u.toLinearMap)) (jetChange u r p) = p := by
  simp [jetChange]

theorem jetChange_rows (u : E ≃ₗ[ℝ] F) (r : F →ₗ[ℝ] ℝ) (p q : E × ℝ) (a b : ℝ) :
    jetChange u r (a • p+b • q) = a • jetChange u r p+b • jetChange u r q := by
  ext <;> simp [jetChange, map_add, map_smul]
  ring

theorem restrict_after_contact (u : E ≃ₗ[ℝ] F) (X C : E →ₗ[ℝ] E)
    (Y R : F →ₗ[ℝ] F) (x : E) :
    (LinearMap.id - R : F →ₗ[ℝ] F) (contact u X C Y (u x)) =
      (LinearMap.id - R : F →ₗ[ℝ] F) (Y (u x)) - (LinearMap.id - R : F →ₗ[ℝ] F) (u (X x - C x)) := by
  rw [contact, LinearMap.sub_apply Y, transport_apply, LinearMap.sub_apply X, map_sub]

#print axioms Overlap.PhysicalDraw.transport
#print axioms Overlap.PhysicalDraw.transport_apply
#print axioms Overlap.PhysicalDraw.transport_trans
#print axioms Overlap.PhysicalDraw.contact
#print axioms Overlap.PhysicalDraw.contact_ward
#print axioms Overlap.PhysicalDraw.contact_trans
#print axioms Overlap.PhysicalDraw.contact_rows
#print axioms Overlap.PhysicalDraw.jetChange
#print axioms Overlap.PhysicalDraw.jetChange_trans
#print axioms Overlap.PhysicalDraw.jetChange_inv
#print axioms Overlap.PhysicalDraw.jetChange_rows
#print axioms Overlap.PhysicalDraw.restrict_after_contact

end Overlap.PhysicalDraw
