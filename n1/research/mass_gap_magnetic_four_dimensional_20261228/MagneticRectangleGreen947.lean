import XuGap.MagneticGreen947
import XuGap.MagneticMeasureBounds947
namespace XuGap.MagneticRectangleGreen947
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open XuGap.MagneticGreen947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Actual rectangle x-coordinate Green identity, with the unitary
magnetic transition and genuine Haar circle spectators. All integrals
are justified by continuity on the finite original cell. -/
theorem rectangle_green_x (f g fx gx:Rect→E) (c:Rect→ℂ) (ω:UnitAddCircle→ℂ)
    (hf:Continuous f) (hg:Continuous g) (hfx:Continuous fx) (hgx:Continuous gx) (hc:Continuous c)
    (hfd:∀ x y,HasDerivAt (fun t:ℝ=>f (t,y)) (fx (x,y)) x)
    (hgd:∀ x y,HasDerivAt (fun t:ℝ=>g (t,y)) (gx (x,y)) x)
    (hanti:∀ z,star (c z)+c z=0) (hω:∀ y,‖ω y‖=1)
    (hfs:∀ y,f (1,y)=ω y • f (0,y)) (hgs:∀ y,g (1,y)=ω y • g (0,y)) :
    (∫ z,⟪fx z+c z • f z,g z⟫_ℂ ∂magMeasure) =
      -(∫ z,⟪f z,gx z+c z • g z⟫_ℂ ∂magMeasure) := by
  letI := magMeasure_finite
  let L : Rect→ℂ := fun z=>⟪fx z+c z • f z,g z⟫_ℂ
  let R : Rect→ℂ := fun z=>⟪f z,gx z+c z • g z⟫_ℂ
  have hLc : Continuous L := (hfx.add (hc.smul hf)).inner hg
  have hRc : Continuous R := hf.inner (hgx.add (hc.smul hg))
  have hLi : Integrable L magMeasure := (continuous_plane_memLp 1 L hLc).integrable (by norm_num)
  have hRi : Integrable R magMeasure := (continuous_plane_memLp 1 R hRc).integrable (by norm_num)
  unfold magMeasure at hLi hRi ⊢
  apply green_fubini_left _ _ L R hLi hRi
  filter_upwards [] with y
  exact magnetic_green_Ico (fun t=>f (t,y)) (fun t=>g (t,y))
    (fun t=>fx (t,y)) (fun t=>gx (t,y)) (fun t=>c (t,y)) (ω y)
    (fun x=>hfd x y) (fun x=>hgd x y)
    (hfx.comp (continuous_id.prodMk continuous_const))
    (hgx.comp (continuous_id.prodMk continuous_const))
    (hc.comp (continuous_id.prodMk continuous_const))
    (fun t=>hanti (t,y)) (hω y) (hfs y) (hgs y)

/-- Actual rectangle Haar y-coordinate Green identity in the same
magnetic measure, with the original periodic lift and affine connection. -/
theorem rectangle_green_y (f g fy gy:Rect→E) (c:Rect→ℂ)
    (hf:Continuous f) (hg:Continuous g) (hfy:Continuous fy) (hgy:Continuous gy) (hc:Continuous c)
    (hfd:∀ x y:ℝ,HasDerivAt (fun t:ℝ=>f (x,(t:UnitAddCircle))) (fy (x,(y:UnitAddCircle))) y)
    (hgd:∀ x y:ℝ,HasDerivAt (fun t:ℝ=>g (x,(t:UnitAddCircle))) (gy (x,(y:UnitAddCircle))) y)
    (hanti:∀ z,star (c z)+c z=0) :
    (∫ z,⟪fy z+c z • f z,g z⟫_ℂ ∂magMeasure) =
      -(∫ z,⟪f z,gy z+c z • g z⟫_ℂ ∂magMeasure) := by
  letI := magMeasure_finite
  let L : Rect→ℂ := fun z=>⟪fy z+c z • f z,g z⟫_ℂ
  let R : Rect→ℂ := fun z=>⟪f z,gy z+c z • g z⟫_ℂ
  have hLc : Continuous L := (hfy.add (hc.smul hf)).inner hg
  have hRc : Continuous R := hf.inner (hgy.add (hc.smul hg))
  have hLi : Integrable L magMeasure := (continuous_plane_memLp 1 L hLc).integrable (by norm_num)
  have hRi : Integrable R magMeasure := (continuous_plane_memLp 1 R hRc).integrable (by norm_num)
  unfold magMeasure at hLi hRi ⊢
  apply green_fubini_right _ _ L R hLi hRi
  filter_upwards [] with x
  exact magnetic_green_circle (fun t=>f (x,t)) (fun t=>g (x,t))
    (fun t=>fy (x,t)) (fun t=>gy (x,t)) (fun t=>c (x,t))
    (hfd x) (hgd x)
    (hfy.comp (continuous_const.prodMk continuous_id))
    (hgy.comp (continuous_const.prodMk continuous_id))
    (hc.comp (continuous_const.prodMk continuous_id))
    (fun t=>hanti (x,t))

end
end XuGap.MagneticRectangleGreen947
#print axioms XuGap.MagneticRectangleGreen947.rectangle_green_x
#print axioms XuGap.MagneticRectangleGreen947.rectangle_green_y
