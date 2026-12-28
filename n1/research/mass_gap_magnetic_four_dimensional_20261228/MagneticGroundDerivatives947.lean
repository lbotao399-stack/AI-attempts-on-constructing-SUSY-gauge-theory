import XuGap.MagneticGroundFrame947
import XuGap.MagneticCovariantFourier947
namespace XuGap.MagneticGroundDerivatives947
noncomputable section
open XuGap.MagneticGroundFrame947 XuGap.MagneticTheta947
open XuGap.MagneticLandauFourierSynthesis947 XuGap.MagneticCovariantFourier947

def groundY (m:ℕ) (r:Fin m) (x:ℝ) (y:UnitAddCircle) : ℂ :=
  (2*(Real.pi:ℂ)*Complex.I) * (∑' k:ℤ, (k:ℂ)*
    (gaussianCoeff m (amplitude m r) k x * fourier k y))

def groundX (m:ℕ) (r:Fin m) (x:ℝ) (y:UnitAddCircle) : ℂ :=
  -Complex.I*groundY m r x y -
    (2*(Real.pi:ℂ)*(m:ℂ)*(x:ℂ))*ground m r x y

theorem groundY_continuous (m:ℕ) (hm:0 < m) (r:Fin m) :
    Continuous (fun z:ℝ×UnitAddCircle=>groundY m r z.1 z.2) := by
  unfold groundY
  simpa only [pow_one] using continuous_const.mul (ground_weighted_continuous m hm r 1)

theorem groundX_continuous (m:ℕ) (hm:0 < m) (r:Fin m) :
    Continuous (fun z:ℝ×UnitAddCircle=>groundX m r z.1 z.2) := by
  unfold groundX
  exact (continuous_const.mul (groundY_continuous m hm r)).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      (ground_joint_continuous m hm r))

theorem groundY_deriv (m:ℕ) (hm:0 < m) (r:Fin m) (x y:ℝ) :
    HasDerivAt (fun t:ℝ=>ground m r x (t:UnitAddCircle)) (groundY m r x (y:UnitAddCircle)) y := by
  have h := theta_y_deriv m hm (amplitude m r) 1 x y (amplitude_bound m r)
  have he : (fun t:ℝ=>ground m r x (t:UnitAddCircle))=theta m (amplitude m r) x :=
    funext (fun t=>ground_theta_lift m hm r x t)
  rw [he,groundY,←tsum_mul_left]
  convert h using 1
  apply tsum_congr
  intro k
  ring

theorem groundX_deriv (m:ℕ) (hm:0 < m) (r:Fin m) (x:ℝ) (y:UnitAddCircle) :
    HasDerivAt (fun t=>ground m r t y) (groundX m r x y) x := by
  induction y using QuotientAddGroup.induction_on with
  | _ y =>
    have h := theta_x_deriv m hm (amplitude m r) 1 x y (amplitude_bound m r)
    have he : (fun t=>ground m r t (y:UnitAddCircle))=
        fun t=>theta m (amplitude m r) t y :=
      funext (fun t=>ground_theta_lift m hm r t y)
    have hY := (groundY_deriv m hm r x y).deriv
    have hz := theta_landau m hm (amplitude m r) 1 x y (amplitude_bound m r)
    have h0 : deriv (fun t=>theta m (amplitude m r) t y) x=groundX m r x (y:UnitAddCircle) := by
      rw [←he,groundX,ground_theta_lift m hm r,←hY]
      have hh : (fun t:ℝ=>ground m r x (t:UnitAddCircle))=theta m (amplitude m r) x :=
        funext (fun t=>ground_theta_lift m hm r x t)
      rw [hh,he]
      linear_combination hz
    rw [he,←h0]
    exact h.differentiableAt.hasDerivAt

/-- Exact null equation for every actual ground frame section with its
original covariant y derivative. -/
theorem ground_landau_equation (m:ℕ) (r:Fin m) (x:ℝ) (y:UnitAddCircle) :
    groundX m r x y+Complex.I*covY m (fun x y=>ground m r x y) (groundY m r) x y=0 := by
  unfold groundX covY
  linear_combination (-(2*(Real.pi:ℂ)*(m:ℂ)*(x:ℂ))*ground m r x y)*Complex.I_mul_I

end
end XuGap.MagneticGroundDerivatives947
#print axioms XuGap.MagneticGroundDerivatives947.groundY_continuous
#print axioms XuGap.MagneticGroundDerivatives947.groundX_continuous
#print axioms XuGap.MagneticGroundDerivatives947.groundY_deriv
#print axioms XuGap.MagneticGroundDerivatives947.groundX_deriv
#print axioms XuGap.MagneticGroundDerivatives947.ground_landau_equation
