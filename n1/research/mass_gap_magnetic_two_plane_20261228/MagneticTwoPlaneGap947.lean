import XuGap.MagneticSmoothResidueGraph947
import XuGap.MagneticLandauNormIdentity947
import XuGap.MagneticSmoothWeakPairing947
import XuGap.MagneticLandauAdjointDecay947
namespace XuGap.MagneticTwoPlaneGap947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.MagneticLandauFourier947 XuGap.MagneticCovariantFourier947
open XuGap.MagneticSmoothResidueGraph947 XuGap.MagneticLandauNormIdentity947
open XuGap.MagneticSmoothWeakPairing947 XuGap.MagneticLandauAdjointDecay947

def firstOrder (m:ℕ) (s:ℝ) (u ux uy:ℝ→UnitAddCircle→ℂ) (x:ℝ) (y:UnitAddCircle):ℂ :=
  (s:ℂ)*ux x y+Complex.I*covY m u uy x y

/-- Exact first-order two-plane operator coefficient with the original
signed gauge connection and actual x/y derivatives. -/
theorem firstOrder_coeff (m:ℕ) (s:ℝ) (u ux uy:ℝ→UnitAddCircle→ℂ)
    (huc:∀ x, Continuous (u x)) (huxc:∀ x, Continuous (ux x)) (huyc:∀ x, Continuous (uy x))
    (hyd:∀ (x y:ℝ), HasDerivAt (fun t:ℝ=>u x (t:UnitAddCircle)) (uy x (y:UnitAddCircle)) y)
    (k:ℤ) (x:ℝ) :
    magneticCoeff (firstOrder m s u ux uy) k x =
      (s:ℂ)*magneticCoeff ux k x +
        (2*(Real.pi:ℂ)*((m:ℂ)*(x:ℂ)-(k:ℂ)))*magneticCoeff u k x := by
  have hc : Continuous (covY m u uy x) :=
    (huyc x).sub (continuous_const.mul (huc x))
  have h1 : Integrable (fun y:UnitAddCircle => fourier (-k) y*((s:ℂ)*ux x y)) AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul (continuous_const.mul (huxc x))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun y:UnitAddCircle => fourier (-k) y*(Complex.I*covY m u uy x y)) AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul (continuous_const.mul hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he1 : (fun y:UnitAddCircle=>fourier (-k) y*((s:ℂ)*ux x y)) =
      fun y=>(s:ℂ)*(fourier (-k) y*ux x y) := by funext y; ring
  have he2 : (fun y:UnitAddCircle=>fourier (-k) y*(Complex.I*covY m u uy x y)) =
      fun y=>Complex.I*(fourier (-k) y*covY m u uy x y) := by funext y; ring
  unfold magneticCoeff firstOrder fourierCoeff
  simp_rw [smul_eq_mul,mul_add]
  rw [integral_add h1 h2,he1,he2,integral_const_mul,integral_const_mul]
  change (s:ℂ)*magneticCoeff ux k x+Complex.I*magneticCoeff (covY m u uy) k x=_
  rw [covY_coeff m u uy huc huyc hyd]
  unfold magneticCoeff fourierCoeff
  simp only [smul_eq_mul]
  linear_combination (-(2*(Real.pi:ℂ))*((m:ℂ)*(x:ℂ)-(k:ℂ))*
    (∫ y : UnitAddCircle, fourier (-k) y*u x y ∂AddCircle.haarAddCircle)) * Complex.I_mul_I


/-- Physical two-plane smooth gap on the empty-ground-state adjoint
branch or on the original Gaussian-complement annihilator branch.
The exact energy norm is that of the magnetic fundamental rectangle. -/
theorem physical_twoPlane_floor (m:ℕ) (hm:0 < m) (s:ℝ) (hs:s=1 ∨ s=(-1))
    (u ux uy:ℝ→UnitAddCircle→ℂ)
    (hu:Continuous (fun z:ℝ×UnitAddCircle => u z.1 z.2))
    (hux:Continuous (fun z:ℝ×UnitAddCircle => ux z.1 z.2))
    (huy:Continuous (fun z:ℝ×UnitAddCircle => uy z.1 z.2))
    (hxd:∀ x y, HasDerivAt (fun t:ℝ => u t y) (ux x y) x)
    (hyd:∀ (x y:ℝ), HasDerivAt (fun t:ℝ => u x (t:UnitAddCircle)) (uy x (y:UnitAddCircle)) y)
    (hseam:∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y)
    (ho: s=1 → ∀ r:Fin m, ∫ t:ℝ, Real.exp (-(2*Real.pi*(m:ℝ))*t^2/2) •
      magneticCoeff u (r.val:ℤ) (t+(r.val:ℝ)/(m:ℝ))=0) :
    ENNReal.ofReal (2*(2*Real.pi*(m:ℝ))) *
       (∫⁻ z, ENNReal.ofReal (‖u z.1 z.2‖^2) ∂magMeasure) ≤
       ∫⁻ z, ENNReal.ofReal (‖firstOrder m s u ux uy z.1 z.2‖^2) ∂magMeasure := by
  let a := 2*Real.pi*(m:ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  let d := firstOrder m s u ux uy
  have hdc : Continuous (fun z:ℝ×UnitAddCircle => d z.1 z.2) := by
    unfold d firstOrder covY
    exact (continuous_const.mul hux).add
      (continuous_const.mul (huy.sub ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul hu)))
  have hdseam : ∀ x y, d (x+1) y=fourier (m:ℤ) y*d x y := by
    intro x y
    unfold d firstOrder
    rw [magnetic_x_seam m u ux hseam hxd,covY_seam m u uy hseam hyd]
    ring
  have hfiber (r:Fin m) :
      ENNReal.ofReal (2*a)*(∫⁻ t, ENNReal.ofReal (‖magneticCoeff u (r.val:ℤ) t‖^2)) ≤
      ∫⁻ t, ENNReal.ofReal (‖magneticCoeff d (r.val:ℤ) t‖^2) := by
    let b := (r.val:ℝ)/(m:ℝ)
    let f := fun t:ℝ=>magneticCoeff u (r.val:ℤ) (t+b)
    let f' := fun t:ℝ=>magneticCoeff ux (r.val:ℤ) (t+b)
    let g := fun t:ℝ=>magneticCoeff d (r.val:ℤ) (t+b)
    obtain ⟨hf,hfc',hF,hF',hXF⟩ := smooth_residue_graph_moments m hm u ux uy hu hux huy hxd hyd hseam r
    change (∀ t, HasDerivAt f (f' t) t) at hf
    change Continuous f' at hfc'
    change Integrable (fun t=>‖f t‖^2) at hF
    change Integrable (fun t=>‖f' t‖^2) at hF'
    change Integrable (fun t=>t^2*‖f t‖^2) at hXF
    have he (t:ℝ) : g t=s • f' t+(a*t) • f t := by
      unfold g d
      rw [firstOrder_coeff m s u ux uy
        (fun x=>hu.curry_right) (fun x=>hux.curry_right) (fun x=>huy.curry_right) hyd]
      have hh : (m:ℂ)*((t:ℝ)+b:ℝ)-(r.val:ℤ)=(m:ℂ)*(t:ℂ) := by
        unfold b
        push_cast
        have hn : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
        field_simp
        ring
      rw [hh]
      unfold f f' a
      simp only [Complex.real_smul]
      push_cast
      ring
    have hg0 := XuGap.MagneticLandauUnwrappedMoments947.magnetic_residue_L2 m hm d hdc
      (magneticCoeff_continuous d hdc) hdseam r
    have hshift := measurePreserving_add_right (volume:Measure ℝ) b
    have hg : Integrable (fun t=>‖g t‖^2) := (hshift.integrable_comp hg0.aestronglyMeasurable).2 hg0
    have hfloor : 2*a*(∫ t,‖f t‖^2) ≤ ∫ t,‖g t‖^2 := by
      simp_rw [he]
      rcases hs with rfl|rfl
      · simp only [one_smul]
        exact smooth_graph_annihilator_floor a ha f f' hf hfc' hF hF' hXF (ho rfl r)
      · simp only [neg_one_smul]
        exact adjoint_graph_moments_floor a f f' hf hfc' hF hF' hXF
    have hENN : ENNReal.ofReal (2*a)*(∫⁻ t, ENNReal.ofReal (‖f t‖^2)) ≤
        ∫⁻ t, ENNReal.ofReal (‖g t‖^2) := by
      rw [←ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall (fun t=>sq_nonneg ‖f t‖)),
        ←ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall (fun t=>sq_nonneg ‖g t‖)),
        ←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hfloor
    have hleft := hshift.lintegral_comp (((magneticCoeff_continuous u hu (r.val:ℤ)).norm.pow 2).measurable.ennreal_ofReal)
    have hright := hshift.lintegral_comp (((magneticCoeff_continuous d hdc (r.val:ℤ)).norm.pow 2).measurable.ennreal_ofReal)
    change (∫⁻ t, ENNReal.ofReal (‖f t‖^2)) = _ at hleft
    change (∫⁻ t, ENNReal.ofReal (‖g t‖^2)) = _ at hright
    rw [hleft,hright] at hENN
    exact hENN
  change ENNReal.ofReal (2*a)*(∫⁻ z, ENNReal.ofReal (‖u z.1 z.2‖^2) ∂magMeasure) ≤
    ∫⁻ z, ENNReal.ofReal (‖d z.1 z.2‖^2) ∂magMeasure
  rw [←residue_joint_norm_identity m hm u hu (magneticCoeff_continuous u hu) hseam,
    ←residue_joint_norm_identity m hm d hdc (magneticCoeff_continuous d hdc) hdseam,
    ←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hfiber


end
end XuGap.MagneticTwoPlaneGap947
#print axioms XuGap.MagneticTwoPlaneGap947.firstOrder_coeff

#print axioms XuGap.MagneticTwoPlaneGap947.physical_twoPlane_floor
