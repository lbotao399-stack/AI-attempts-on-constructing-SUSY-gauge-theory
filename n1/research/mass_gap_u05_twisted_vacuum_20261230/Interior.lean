import TwistedVacuum.Reads

/-! Factor the two interiors, including reversal of a normal path. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


theorem cell_tangent (β : ℝ) (S : Axes) (U V : Config n) (x : Site n)
    (h : μ ≠ a) (k : ν ≠ a) :
    cell β S (paste a U V) x μ ν =
    if low a x then cell β (S.erase a) U x μ ν
    else cell β (S.erase a) V (reflect a x) μ ν := by
  unfold cell route
  simp only [paste_tangent _ _ _ _ h, paste_tangent _ _ _ _ k, transverse_low _ h,
    transverse_low _ k, glue_erase S x h, glue_erase S x k, glue_reflect S x h,
    glue_reflect S x k,reflect_transverse _ h.symm,reflect_transverse _ k.symm]
  split <;> rfl

omit [NeZero n] in
theorem plain_axis (S : Axes) (x : Site n) (a : Fin 4) : glue (S.erase a) x a = 1 :=
  no_glue (by simp) _

theorem cell_normal_pos (β : ℝ) (S : Axes) (U V : Config n) (e : ν ≠ a)
    (b : ¬ border a x) (h : low a x) :
    cell β S (paste a U V) x a ν = cell β (S.erase a) U x a ν := by
  have t := (transverse_border x e).not.mpr b
  unfold cell route
  rw [paste_pos U V h (fun q => (e q.1)),
    paste_pos U V ((transverse_low x e).mpr h) (fun q => t q.2),
    paste_pos U V h (fun q => b q.2),
    paste_pos U V ((next_same b).mpr h) (fun q => e q.1),
    glue_erase S _ e, plain_axis, glue_plain (fun q => b (Or.inr q))]

theorem reverse_face (β : ℝ) (A B C D : SU2) :
    face β (A * D⁻¹) (C⁻¹ * B) = face β (B * D) (C * A) := by
  rw [← face_left β C, mul_inv_cancel_left, ← face_right β D, mul_assoc,
    mul_assoc,inv_mul_cancel,mul_one,face_symm]

theorem cell_normal_neg (β : ℝ) (S : Axes) (U V : Config n) (e : ν ≠ a)
    (b : ¬ border a x) (h : ¬ low a x) :
    cell β S (paste a U V) x a ν = cell β (S.erase a) V (back a x) a ν := by
  have t := (transverse_border x e).not.mpr b
  unfold cell route
  rw [paste_neg U V h (fun q => e q.1),
    paste_neg U V ((transverse_low x e).not.mpr h) (fun q => t q.2),
    paste_neg U V h (fun q => b q.2),
    paste_neg U V ((next_same b).not.mpr h) (fun q => e q.1),
    mirror_tangent _ _ _ e,mirror_normal,mirror_normal,mirror_tangent _ _ _ e,
    glue_back S _ e,plain_axis,glue_plain (fun q => b (Or.inr q)),
    back_advance,back_transverse _ e,map_inv]
  exact reverse_face β _ _ _ _

#print axioms TwistedVacuum.cell_tangent
#print axioms TwistedVacuum.plain_axis
#print axioms TwistedVacuum.cell_normal_pos
#print axioms TwistedVacuum.reverse_face
#print axioms TwistedVacuum.cell_normal_neg

end TwistedVacuum
end
