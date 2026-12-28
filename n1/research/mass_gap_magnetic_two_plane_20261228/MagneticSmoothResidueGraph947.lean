import XuGap.MagneticLandauUnwrappedMoments947
import XuGap.MagneticCovariantFourier947
import XuGap.MagneticFourierXDerivative947
namespace XuGap.MagneticSmoothResidueGraph947
noncomputable section
open MeasureTheory
open XuGap.MagneticLandauFourier947 XuGap.MagneticLandauUnwrappedMoments947
open XuGap.MagneticCovariantFourier947 XuGap.MagneticFourierXDerivative947

/-- Actual continuous parameter Fourier read: joint continuity curries
to the compact-fiber continuous-map topology, then the bounded L²
Fourier functional gives continuous coefficients. -/
theorem magneticCoeff_continuous (u : ℝ→UnitAddCircle→ℂ)
    (hu:Continuous (fun z:ℝ×UnitAddCircle=>u z.1 z.2)) (k:ℤ) :
    Continuous (magneticCoeff u k) := by
  let v : C(ℝ×UnitAddCircle,ℂ) := ⟨_,hu⟩
  let read : C(UnitAddCircle,ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (@fourierBasis 1 _ k)).comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)
  have hread (f : C(UnitAddCircle,ℂ)) : read f = fourierCoeff f k := by
    unfold read
    rw [ContinuousLinearMap.comp_apply,innerSL_apply,←fourierBasis.repr_apply_apply,
      fourierBasis_repr,fourierCoeff_toLp]
  have he : magneticCoeff u k = fun x => read (v.curry x) := by
    funext x
    rw [hread]
    rfl
  rw [he]
  exact read.continuous.comp v.curry.continuous

theorem magnetic_x_seam (m:ℕ) (u ux:ℝ→UnitAddCircle→ℂ)
    (hseam:∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y)
    (hd:∀ x y, HasDerivAt (fun t:ℝ => u t y) (ux x y) x) :
    ∀ x y, ux (x+1) y=fourier (m:ℤ) y*ux x y := by
  intro x y
  have h1 := ((hd (x+1) y).comp_add_const x 1).deriv
  have h2 := ((hd x y).const_mul (fourier (m:ℤ) y)).deriv
  rw [←h1,←h2]
  congr 1
  funext t
  exact hseam t y

/-- All three graph moments are integrable for the actual centered
residue line of a joint C¹ magnetic cover section. The y moment is
provided by the covariant-y section rather than an assumed Fourier
tail, and the x moment by the exact x derivative read. -/
theorem smooth_residue_graph_moments (m:ℕ) (hm:0 < m)
    (u ux uy : ℝ→UnitAddCircle→ℂ)
    (hu:Continuous (fun z:ℝ×UnitAddCircle => u z.1 z.2))
    (hux:Continuous (fun z:ℝ×UnitAddCircle => ux z.1 z.2))
    (huy:Continuous (fun z:ℝ×UnitAddCircle => uy z.1 z.2))
    (hxd:∀ x y, HasDerivAt (fun t:ℝ => u t y) (ux x y) x)
    (hyd:∀ (x y:ℝ), HasDerivAt (fun t:ℝ => u x (t:UnitAddCircle)) (uy x (y:UnitAddCircle)) y)
    (hseam:∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y)
    (r:Fin m) :
    let b := (r.val:ℝ)/(m:ℝ)
    let f := fun t:ℝ => magneticCoeff u (r.val:ℤ) (t+b)
    let f' := fun t:ℝ => magneticCoeff ux (r.val:ℤ) (t+b)
    (∀ t, HasDerivAt f (f' t) t) ∧ Continuous f' ∧
      Integrable (fun t => ‖f t‖^2) ∧ Integrable (fun t => ‖f' t‖^2) ∧
      Integrable (fun t => t^2*‖f t‖^2) := by
  let b := (r.val:ℝ)/(m:ℝ)
  let f := fun t:ℝ => magneticCoeff u (r.val:ℤ) (t+b)
  let f' := fun t:ℝ => magneticCoeff ux (r.val:ℤ) (t+b)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hxseam := magnetic_x_seam m u ux hseam hxd
  let w := covY m u uy
  have hw : Continuous (fun z:ℝ×UnitAddCircle => w z.1 z.2) := by
    unfold w covY
    exact huy.sub ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul hu)
  have hwseam := covY_seam m u uy hseam hyd
  have hf0 := magnetic_residue_L2 m hm u hu (magneticCoeff_continuous u hu) hseam r
  have hf1 := magnetic_residue_L2 m hm ux hux (magneticCoeff_continuous ux hux) hxseam r
  have hfw := magnetic_residue_L2 m hm w hw (magneticCoeff_continuous w hw) hwseam r
  have hshift := measurePreserving_add_right (volume:Measure ℝ) b
  have h0 : Integrable (fun t=>‖f t‖^2) := (hshift.integrable_comp hf0.aestronglyMeasurable).2 hf0
  have h1 : Integrable (fun t=>‖f' t‖^2) := (hshift.integrable_comp hf1.aestronglyMeasurable).2 hf1
  have h2 : Integrable (fun t => ‖magneticCoeff w (r.val:ℤ) (t+b)‖^2) :=
    (hshift.integrable_comp hfw.aestronglyMeasurable).2 hfw
  have hcoeff (t:ℝ) : magneticCoeff w (r.val:ℤ) (t+b)
      = (-(2*(Real.pi:ℂ)*Complex.I) * ((m:ℂ)*(t:ℂ)))*f t := by
    rw [show w=covY m u uy from rfl,covY_coeff m u uy
      (fun x=>hu.curry_right) (fun x=>huy.curry_right) hyd]
    unfold f b
    have hb : (m:ℂ)*((t:ℝ)+(r.val:ℝ)/(m:ℝ):ℝ)-(r.val:ℤ) = (m:ℂ)*(t:ℂ) := by
      push_cast
      have hn : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
      field_simp
      ring
    rw [hb]
  have he (t:ℝ) : ‖magneticCoeff w (r.val:ℤ) (t+b)‖^2 =
      (2*Real.pi*(m:ℝ))^2*(t^2*‖f t‖^2) := by
    rw [hcoeff,norm_mul,norm_mul,norm_mul,norm_neg,norm_mul,norm_mul,
      Complex.norm_I,Complex.norm_real,Complex.norm_real,Complex.norm_natCast,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
    simp only [mul_pow,sq_abs]
    ring_nf
  simp_rw [he] at h2
  have hn : (2*Real.pi*(m:ℝ))^2 ≠ 0 := by positivity
  have h3 := h2.const_mul ((2*Real.pi*(m:ℝ))^2)⁻¹
  have h3' : Integrable (fun t => t^2*‖f t‖^2) := by
    convert h3 using 1
    funext t
    rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  refine ⟨?_,?_,h0,h1,h3'⟩
  · intro t
    exact (magneticCoeff_x_derivative u ux hu hux hxd (r.val:ℤ) (t+b)).comp_add_const t b
  · exact (magneticCoeff_continuous ux hux _).comp (continuous_id.add continuous_const)

end
end XuGap.MagneticSmoothResidueGraph947
#print axioms XuGap.MagneticSmoothResidueGraph947.magneticCoeff_continuous
#print axioms XuGap.MagneticSmoothResidueGraph947.magnetic_x_seam
#print axioms XuGap.MagneticSmoothResidueGraph947.smooth_residue_graph_moments
