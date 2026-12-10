import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-! Algebraic helpers for R119 electric structural supplier.
    Real radial PDE, spectral theorem and subordinator construction are
    analytic, not asserted Lean formalized. -/
namespace D06R119ElectricBernstein

theorem complete_square (t lam v z : ℝ) (h : t+lam ≠ 0) :
    t*z^2+lam*(v+z)^2 =
    (t+lam)*(z+lam*v/(t+lam))^2 + lam*t/(t+lam)*v^2 := by
  field_simp
  ring

theorem positive_fraction (t lam : ℝ) (ht : 0<t) (h : 0≤lam) :
    0≤lam*t/(lam+t) := by positivity

theorem spectral_rewrite (t lam : ℝ) (h : t+lam ≠ 0) :
    lam-lam^2/(t+lam) = lam*t/(t+lam) := by
  field_simp
  ring

theorem difference_fraction (t a b : ℝ) (ha : a+t≠0) (hb : b+t≠0) :
    b*t/(b+t)-a*t/(a+t) = (b-a)*t^2/((b+t)*(a+t)) := by
  field_simp
  ring

theorem coupled_square {A : Type*} [Ring A] (D S : A) (h : S*D=D*S) :
    (D+S)^2 = D^2+2*(D*S)+S^2 := by
  rw [pow_two,add_mul,mul_add,mul_add,h]
  noncomm_ring

theorem coupled_commute {A : Type*} [Ring A] (R D S : A)
    (hd : R*D=D*R) (hs : R*S=S*R) :
    R*(D+S)^2=(D+S)^2*R := by
  have h : R*(D+S)=(D+S)*R := by rw [mul_add,add_mul,hd,hs]
  rw [pow_two,←mul_assoc,h,mul_assoc,h,mul_assoc]

theorem conjugate_ratio {A : Type*} [Ring A] (K Ki U Ui F Fi : A)
    (hu : U*Ui=1) (h : Ui*K*U=F) (hki : Ki*K=1) (hf : F*Fi=1) :
    Ki*U*K=U*Fi*K := by
  have h0 : K*U=U*F := by
    calc
      _=(U*Ui)*(K*U) := by simp [hu]
      _=U*(Ui*K*U) := by simp [mul_assoc]
      _=U*F := by rw [h]
  have h1 : Ki*U=U*Fi := by
    calc
      _ = Ki*(U*(F*Fi)) := by simp [hf]
      _ = Ki*((U*F)*Fi) := by rw [mul_assoc]
      _ = Ki*((K*U)*Fi) := by rw [←h0]
      _ = (Ki*K)*U*Fi := by simp [mul_assoc]
      _ = _ := by simp [hki]
  rw [h1]

#print axioms complete_square
#print axioms positive_fraction
#print axioms spectral_rewrite
#print axioms difference_fraction
#print axioms coupled_square
#print axioms coupled_commute
#print axioms conjugate_ratio

theorem parabolic_supersolution (a r r₀ : ℝ)
    (ha : 0≤a) (ha₁ : a≤1) (hr₀ : 0≤r₀) (hr : r₀≤r) :
    0≤(1-a^2)*r*(r-r₀)+a*r+1 := by
  have hrp : 0≤r := le_trans hr₀ hr
  have h0 : 0≤1-a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (by linarith : 0≤1+a)]
  positivity

theorem stationary_supersolution (a r : ℝ) (ha : 0≤a) (ha₁ : a≤1) (hr : 0≤r) :
    0≤(1-a^2)*r^2+a*r+1 := by
  have h0 : 0≤1-a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (by linarith : 0≤1+a)]
  positivity

theorem radial_weight_price (b r : ℝ) (h : r≤b) :
    (95/100:ℝ)*(1-1/20)*b≤2*(b-r)+(95/100)*(r-b/20) := by linarith

theorem low_rate_margin : ((95/100:ℝ)*(1-1/20)-2*40/2000) > 86/100 := by norm_num

theorem high_rate_mgf (z T t : ℝ) (_hz : 0<z) (hT : z<T) (ht : T≤t) :
    z*t/(t-z)≤z*T/(T-z) := by
  have h1 : 0<t-z := by linarith
  have h2 : 0<T-z := by linarith
  apply (div_le_div_iff₀ h1 h2).2
  nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr ht)]

#print axioms parabolic_supersolution
#print axioms stationary_supersolution
#print axioms radial_weight_price
#print axioms low_rate_margin
#print axioms high_rate_mgf

end D06R119ElectricBernstein

