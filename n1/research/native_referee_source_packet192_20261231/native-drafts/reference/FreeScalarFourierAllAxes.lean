import FreeAxialFourierCombinedLite
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.Pi

/-! Lift the exact axial free scalar Fourier/Laplace integral to every
spatial vector, using an actual orthogonal Householder map (possibly
determinant −1; scalar kernel is O(3)-invariant). No free field
rotation/positivity assumption enters this scalar integration. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace FreeScalarFourierAllAxes

abbrev X3:=EuclideanSpace ℝ (Fin 3)
def e : X3:=EuclideanSpace.single 0 1
def axis (r:X3):X3:=‖r‖•e

theorem e_norm:‖e‖=1 := by simp [e]
theorem axis_norm(r:X3):‖axis r‖=‖r‖ := by simp [axis,e_norm,abs_of_nonneg (norm_nonneg _)]

def align(r:X3):X3≃ₗᵢ[ℝ]X3 :=
  if r+axis r=0 then LinearIsometryEquiv.neg ℝ else
    (ℝ ∙ (r+axis r)).reflection

theorem align_axis(r:X3):align r r=axis r := by
  by_cases h:r+axis r=0
  · have a: -r=axis r:=by linear_combination h
    simpa [align,h] using a
  · rw [align,if_neg h,Submodule.reflection_singleton_apply]
    have en:2*⟪r+axis r,r⟫_ℝ=‖r+axis r‖^2:=by
      rw [norm_add_sq_real]
      simp only [real_inner_add_left,real_inner_self_eq_norm_sq,axis_norm]
      rw [real_inner_comm (axis r) r]
      ring
    have d:‖r+axis r‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr h)
    have eq:(2:ℝ)*(⟪r+axis r,r⟫_ℝ/‖r+axis r‖^2)=1:=by
      field_simp [d]
      exact en
    rw [←smul_assoc]
    change (2:ℝ)*_ • _ - _ = _
    rw [eq,one_smul,add_sub_cancel_left]

def scalarShell (τ:ℝ) (r p:X3):ℂ :=
  Complex.exp (-Complex.I*(⟪r,p⟫_ℝ:ℂ)) *
    ((Real.exp (-τ*‖p‖)/‖p‖:ℝ):ℂ)

theorem shell_align (τ:ℝ)(r p:X3):
    scalarShell τ r p=scalarShell τ (axis r) (align r p) := by
  unfold scalarShell
  rw [LinearIsometryEquiv.norm_map,←align_axis r,(align r).inner_map_map]

/-- Split actual three-space coordinates into q and the two transverse
coordinates, preserving product Lebesgue volume. -/
def coords:X3≃ᵐ(ℝ×(ℝ×ℝ)) :=
  (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℝ))))

theorem coords_volume:MeasurePreserving coords volume (volume.prod volume):=by
  exact ((PiLp.volume_preserving_ofLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) 0)).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _:Fin 2=>ℝ)))

theorem shell_axis_coords(τ:ℝ)(r p:X3):
    scalarShell τ (axis r) p=FreeAxialFourierLite.kernel3 τ ‖r‖ (coords p):=by
  have h:⟪axis r,p⟫_ℝ=‖r‖*p 0:=by
    simp [axis,e,EuclideanSpace.inner_single_left]
  have n:‖p‖=Real.sqrt((p 0)^2+(p 1)^2+(p 2)^2):=by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs,add_assoc]
  rw [scalarShell,h,n]
  simp [coords,FreeAxialFourierLite.kernel3,FreeTransverseRadialLite.kernel2]

theorem allAxes_integrable(τ:ℝ)(hτ:0<τ)(r:X3):Integrable (scalarShell τ r) := by
  have aa:=LinearIsometryEquiv.measurePreserving (align r)
  have e:scalarShell τ r=FreeAxialFourierLite.kernel3 τ ‖r‖ ∘ coords ∘ align r:=by
    funext p
    rw [shell_align,shell_axis_coords]
    rfl
  rw [e]
  exact (coords_volume.comp aa).integrable_comp_emb
    ((coords.measurableEmbedding).comp (align r).toHomeomorph.measurableEmbedding) |>.2
      (FreeAxialFourierLite.kernel3_integrable τ _ hτ)

theorem allAxes_integral(τ:ℝ)(hτ:0<τ)(r:X3):
    ∫ p:X3, scalarShell τ r p=
      (4*(Real.pi:ℂ))/((τ:ℂ)^2+(‖r‖:ℂ)^2) := by
  calc
    _=∫ p:X3,FreeAxialFourierLite.kernel3 τ ‖r‖ (coords (align r p)) := by
      congr 1; funext p; rw [shell_align,shell_axis_coords]
    _=∫ p:ℝ×(ℝ×ℝ),FreeAxialFourierLite.kernel3 τ ‖r‖ p ∂(volume.prod volume):=
      (coords_volume.comp (LinearIsometryEquiv.measurePreserving (align r))).integral_comp
        (coords.measurableEmbedding.comp (align r).toHomeomorph.measurableEmbedding) _
    _=_:=FreeAxialFourierLite.kernel3_integral τ _ hτ

#print axioms FreeScalarFourierAllAxes.align_axis
#print axioms FreeScalarFourierAllAxes.coords_volume
#print axioms FreeScalarFourierAllAxes.allAxes_integral
end FreeScalarFourierAllAxes
