import XuGap.MagneticLandauFourier947
namespace XuGap.MagneticCovariantFourier947
open MeasureTheory Set
open XuGap.MagneticLandauFourier947
noncomputable section


/-- Exact unit-period Fourier derivative by integration of the derivative
of the product with the negative Fourier character. -/
theorem magnetic_y_coeff
    (f f':UnitAddCircle→ℂ) (hf':Continuous f')
    (hd:∀ y:ℝ, HasDerivAt (fun t:ℝ => f (t:UnitAddCircle)) (f' (y:UnitAddCircle)) y)
    (k:ℤ) :
    fourierCoeff f' k = (2*(Real.pi:ℂ)*Complex.I*(k:ℂ))*fourierCoeff f k := by
  let F : ℝ→ℂ := fun y=> fourier (-k) (y:UnitAddCircle)*f (y:UnitAddCircle)
  let B : ℝ→ℂ := fun y=> fourier (-k) (y:UnitAddCircle)*f' (y:UnitAddCircle)
  let c : ℂ := 2*(Real.pi:ℂ)*Complex.I*(k:ℂ)
  have hF (y:ℝ) : HasDerivAt F (-c*F y+B y) y := by
    have h := (hasDerivAt_fourier_neg (1:ℝ) k y).mul (hd y)
    convert h using 1
    dsimp [F,B,c]
    simp only [Complex.ofReal_one,div_one]
    ring
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun y => (hF y).continuousAt)
  have hBc : Continuous B := ((fourier (-k)).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (hf'.comp (AddCircle.continuous_mk' 1))
  have hcF : Continuous (fun y => -c*F y) := continuous_const.mul hFc
  have hi : IntervalIntegrable (fun y => -c*F y+B y) volume 0 1 := (hcF.add hBc).intervalIntegrable 0 1
  have hp : F 1=F 0 := by
    have he : ((1:ℝ):UnitAddCircle)=((0:ℝ):UnitAddCircle) := by simp
    simp only [F,he]
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hi
  rw [hp,sub_self,intervalIntegral.integral_add (hcF.intervalIntegrable 0 1)
    (hBc.intervalIntegrable 0 1),intervalIntegral.integral_const_mul] at hz
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,fourierCoeff_eq_intervalIntegral _ _ 0]
  norm_num only [zero_add,one_div,div_one,one_smul,smul_eq_mul]
  change (∫ y in (0:ℝ)..1, B y) = c*(∫ y in (0:ℝ)..1,F y)
  linear_combination hz

def covY (m:ℕ) (u uy:ℝ→UnitAddCircle→ℂ) (x:ℝ) (y:UnitAddCircle) : ℂ :=
  uy x y-(2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(x:ℂ))*u x y

/-- Covariant y differentiation, unlike raw partial differentiation,
preserves the real magnetic boundary transition exactly. -/
theorem covY_seam (m:ℕ) (u uy:ℝ→UnitAddCircle→ℂ)
    (hu:∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y)
    (hd:∀ (x y:ℝ), HasDerivAt (fun t:ℝ => u x (t:UnitAddCircle)) (uy x (y:UnitAddCircle)) y) :
    ∀ x y, covY m u uy (x+1) y=fourier (m:ℤ) y*covY m u uy x y := by
  intro x y
  induction y using QuotientAddGroup.induction_on with
  | _ y =>
    have h := ((hasDerivAt_fourier (1:ℝ) (m:ℤ) y).mul (hd x y)).deriv
    have he : (fun t:ℝ => u (x+1) (t:UnitAddCircle)) =
        fun t:ℝ => fourier (m:ℤ) (t:UnitAddCircle)*u x (t:UnitAddCircle) :=
      funext (fun t => hu x (t:UnitAddCircle))
    rw [←he,(hd (x+1) y).deriv] at h
    unfold covY
    rw [hu,h]
    push_cast
    simp only [div_one]
    ring

theorem covY_coeff (m:ℕ) (u uy:ℝ→UnitAddCircle→ℂ)
    (huc:∀ x, Continuous (u x)) (huy:∀ x, Continuous (uy x))
    (hd:∀ (x y:ℝ), HasDerivAt (fun t:ℝ => u x (t:UnitAddCircle)) (uy x (y:UnitAddCircle)) y)
    (k:ℤ) (x:ℝ) :
    magneticCoeff (covY m u uy) k x =
      (-(2*(Real.pi:ℂ)*Complex.I)*((m:ℂ)*(x:ℂ)-(k:ℂ))) * magneticCoeff u k x := by
  unfold magneticCoeff covY fourierCoeff
  simp_rw [smul_eq_mul,mul_sub]
  have h1 : Integrable (fun y:UnitAddCircle => fourier (-k) y * uy x y) AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul (huy x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun y:UnitAddCircle => fourier (-k) y *
    ((2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(x:ℂ))*u x y)) AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul (continuous_const.mul (huc x))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub h1 h2]
  have h3 : (fun y:UnitAddCircle => fourier (-k) y *
    ((2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(x:ℂ))*u x y)) =
    fun y=> (2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(x:ℂ))*(fourier (-k) y*u x y) := by funext y; ring
  rw [h3,integral_const_mul]
  change fourierCoeff (uy x) k - _*fourierCoeff (u x) k = _
  rw [magnetic_y_coeff (u x) (uy x) (huy x) (hd x) k]
  unfold fourierCoeff
  simp only [smul_eq_mul]
  ring

end
end XuGap.MagneticCovariantFourier947
#print axioms XuGap.MagneticCovariantFourier947.magnetic_y_coeff
#print axioms XuGap.MagneticCovariantFourier947.covY_seam
#print axioms XuGap.MagneticCovariantFourier947.covY_coeff
