import XuGap.MagneticGroundProjection947
import XuGap.MagneticGroundDerivatives947
import XuGap.MagneticTwoPlaneGap947
namespace XuGap.MagneticProjectedPlane947
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators
open XuGap.MagneticSectionHilbert947 XuGap.MagneticGroundProjection947
open XuGap.MagneticGroundFrame947 XuGap.MagneticGroundDerivatives947
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticLandauFourier947
open XuGap.MagneticCovariantFourier947 XuGap.MagneticTwoPlaneGap947

def coefficients (m:ℕ) (hm:0 < m) (v:sectionSpace m) (r:Fin m) : ℂ :=
  ⟪magLinear m (groundSection m hm r),magLinear m v⟫_ℂ/(groundNormSq m:ℂ)

def projectU (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) : ℂ :=
  ∑ r:Fin m, coefficients m hm v r*ground m r x y

def projectX (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) : ℂ :=
  ∑ r:Fin m, coefficients m hm v r*groundX m r x y

def projectY (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) : ℂ :=
  ∑ r:Fin m, coefficients m hm v r*groundY m r x y

theorem projectU_eq (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) :
    projectU m hm v x y=(groundProjection m hm v).1 (x,y) := by
  unfold projectU groundProjection coefficients
  change _ = (Submodule.subtype (sectionSpace m) (∑ r:Fin m, _ • groundSection m hm r)) (x,y)
  rw [map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem projectU_continuous (m:ℕ) (hm:0 < m) (v:sectionSpace m) :
    Continuous (fun z:Rect=>projectU m hm v z.1 z.2) := by
  simp_rw [projectU_eq]
  exact (groundProjection m hm v).2.1

theorem projectX_continuous (m:ℕ) (hm:0 < m) (v:sectionSpace m) :
    Continuous (fun z:Rect=>projectX m hm v z.1 z.2) := by
  unfold projectX
  exact continuous_finset_sum _ (fun r _=>continuous_const.mul (groundX_continuous m hm r))

theorem projectY_continuous (m:ℕ) (hm:0 < m) (v:sectionSpace m) :
    Continuous (fun z:Rect=>projectY m hm v z.1 z.2) := by
  unfold projectY
  exact continuous_finset_sum _ (fun r _=>continuous_const.mul (groundY_continuous m hm r))

theorem projectX_isDeriv (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) :
    HasDerivAt (fun t=>projectU m hm v t y) (projectX m hm v x y) x := by
  unfold projectU projectX
  exact HasDerivAt.sum (fun r _=>(groundX_deriv m hm r x y).const_mul (coefficients m hm v r))

theorem projectY_isDeriv (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x y:ℝ) :
    HasDerivAt (fun t:ℝ=>projectU m hm v x (t:UnitAddCircle)) (projectY m hm v x (y:UnitAddCircle)) y := by
  unfold projectU projectY
  exact HasDerivAt.sum (fun r _=>(groundY_deriv m hm r x y).const_mul (coefficients m hm v r))

theorem projectU_seam (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) :
    projectU m hm v (x+1) y=fourier (m:ℤ) y*projectU m hm v x y := by
  simp_rw [projectU_eq]
  exact (groundProjection m hm v).2.2 x y

theorem projectU_null (m:ℕ) (hm:0 < m) (v:sectionSpace m) (x:ℝ) (y:UnitAddCircle) :
    firstOrder m 1 (projectU m hm v) (projectX m hm v) (projectY m hm v) x y=0 := by
  unfold firstOrder covY projectU projectX projectY
  norm_num only [Complex.ofReal_one,one_mul]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro r hr
  have h := ground_landau_equation m r x y
  unfold covY at h
  linear_combination (coefficients m hm v r)*h

/-- Actual physical projection removes the exact Gaussian residue rows,
and because each true ground section is a null solution, the original
first-order energy controls the projected complement *without* any
new kernel assumption. -/
theorem projected_plane_floor (m:ℕ) (hm:0 < m)
    (v:sectionSpace m) (ux uy:ℝ→UnitAddCircle→ℂ)
    (hux:Continuous (fun z:Rect=>ux z.1 z.2))
    (huy:Continuous (fun z:Rect=>uy z.1 z.2))
    (hxd:∀ x y, HasDerivAt (fun t:ℝ=>v.1 (t,y)) (ux x y) x)
    (hyd:∀ x y:ℝ, HasDerivAt (fun t:ℝ=>v.1 (x,(t:UnitAddCircle))) (uy x (y:UnitAddCircle)) y) :
    ENNReal.ofReal (2*(2*Real.pi*(m:ℝ))) *
      (∫⁻ z, ENNReal.ofReal (‖v.1 z-projectU m hm v z.1 z.2‖^2) ∂magMeasure) ≤
      ∫⁻ z, ENNReal.ofReal (‖firstOrder m 1 (fun x y=>v.1 (x,y)) ux uy z.1 z.2‖^2) ∂magMeasure := by
  let u : ℝ→UnitAddCircle→ℂ := fun x y=>v.1 (x,y)-projectU m hm v x y
  let dx : ℝ→UnitAddCircle→ℂ := fun x y=>ux x y-projectX m hm v x y
  let dy : ℝ→UnitAddCircle→ℂ := fun x y=>uy x y-projectY m hm v x y
  have hu : Continuous (fun z:Rect=>u z.1 z.2) := v.2.1.sub (projectU_continuous m hm v)
  have hdx : Continuous (fun z:Rect=>dx z.1 z.2) := hux.sub (projectX_continuous m hm v)
  have hdy : Continuous (fun z:Rect=>dy z.1 z.2) := huy.sub (projectY_continuous m hm v)
  have hx : ∀ x y, HasDerivAt (fun t=>u t y) (dx x y) x :=
    fun x y=>(hxd x y).sub (projectX_isDeriv m hm v x y)
  have hy : ∀ x y:ℝ, HasDerivAt (fun t:ℝ=>u x (t:UnitAddCircle)) (dy x (y:UnitAddCircle)) y :=
    fun x y=>(hyd x y).sub (projectY_isDeriv m hm v x y)
  have hs : ∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y := by
    intro x y
    unfold u
    rw [v.2.2,projectU_seam m hm v]
    ring_nf
  have ho (r:Fin m) : ∫ t:ℝ, Real.exp (-(2*Real.pi*(m:ℝ))*t^2/2) •
      magneticCoeff u (r.val:ℤ) (t+(r.val:ℝ)/(m:ℝ))=0 := by
    have he : ∀ x y, u x y=(v-groundProjection m hm v).1 (x,y) := by
      intro x y
      unfold u
      rw [projectU_eq]
      rfl
    have hi := projected_residue_orth m hm v r
    unfold residue at hi
    have hh : u=fun x y=>(v-groundProjection m hm v).1 (x,y) := by funext x y; exact he x y
    rw [hh]
    convert hi using 1
    congr 1
    funext t
    congr 1
    ring_nf
  have hfloor := physical_twoPlane_floor m hm 1 (Or.inl rfl) u dx dy hu hdx hdy hx hy hs (fun _=>ho)
  have hsame (x:ℝ) (y:UnitAddCircle) :
      firstOrder m 1 u dx dy x y=firstOrder m 1 (fun x y=>v.1 (x,y)) ux uy x y := by
    have hz := projectU_null m hm v x y
    unfold firstOrder covY u dx dy at *
    linear_combination -hz
  simp_rw [hsame] at hfloor
  exact hfloor

end
end XuGap.MagneticProjectedPlane947
#print axioms XuGap.MagneticProjectedPlane947.projectU_eq
#print axioms XuGap.MagneticProjectedPlane947.projectU_continuous
#print axioms XuGap.MagneticProjectedPlane947.projectX_continuous
#print axioms XuGap.MagneticProjectedPlane947.projectY_continuous
#print axioms XuGap.MagneticProjectedPlane947.projectX_isDeriv
#print axioms XuGap.MagneticProjectedPlane947.projectY_isDeriv
#print axioms XuGap.MagneticProjectedPlane947.projectU_seam
#print axioms XuGap.MagneticProjectedPlane947.projectU_null
#print axioms XuGap.MagneticProjectedPlane947.projected_plane_floor
