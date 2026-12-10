import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators
namespace D06R128WardVertex

/-- The actual second average in the bond axis has symbol 1-d²/4. -/
theorem clover_second_average (a b c : ℝ) :
    ((a+b)/2+(b+c)/2)/2=(a+2*b+c)/4 := by ring

/-- Linear noncommuting Wilson defect: the trigonometric multiplier
    is exactly an internal quadratic difference, not a total momentum factor. -/
theorem mismatch (cn cr dn pc ps sn cb : ℝ)
    (hcr : cr^2=1-dn^2/4) (hcb : cb=cn*pc-sn*ps) :
    cn*cr^2-cb=cn*((1-pc)-dn^2/4)+ps*sn := by rw [hcr,hcb]; ring

theorem mismatch_price {c a b d e : ℝ} (hc : |c|≤1) (ha : 0≤a) (hb : 0≤b) :
    |c*(a-b)+d*e|≤a+b+|d| * |e| := by
  calc
    |c*(a-b)+d*e| ≤ |c*(a-b)|+|d*e| := abs_add_le _ _ 
    _ = |c| * |a-b|+|d| * |e| := by simp only [abs_mul]
    _ ≤ 1*(|a|+|b|)+|d| * |e| := by
      exact add_le_add (mul_le_mul hc (abs_sub a b) (abs_nonneg _) zero_le_one) le_rfl
    _ = _ := by rw [abs_of_nonneg ha,abs_of_nonneg hb,one_mul]

/-- Exact transverse component of the lattice clover multiplier. -/
theorem weighted_transverse {ι : Type*} (S : Finset ι) (d c a : ι → ℝ)
    (hc : ∀ i ∈ S, (c i)^2=1-(d i)^2/4)
    (ha : ∑ i ∈ S, d i*a i = 0) :
    ∑ i ∈ S, (c i)^2*d i*a i = -(∑ i ∈ S, (d i)^3*a i)/4 := by
  calc
    _ = ∑ i ∈ S, (d i*a i-((d i)^3*a i)/4) := by
      apply Finset.sum_congr rfl; intro i hi; rw [hc i hi]; ring
    _ = (∑ i ∈ S, d i*a i)-(∑ i ∈ S, ((d i)^3*a i)/4) := by rw [Finset.sum_sub_distrib]
    _ = _ := by rw [ha]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]; ring

/-- Real and imaginary polarization formula for Re[-i Aν Σ c² d conj A]. -/
theorem gauge_polarization (x y A B C D : ℝ) (ha : A = -C/4) (hb : B = -D/4) :
    y*A-x*B=(x*D-y*C)/4 := by rw [ha,hb]; ring

theorem gauge_vertex_identity {ι : Type*} (S : Finset ι) (d c a b : ι → ℝ)
    (nu : ι)
    (hc : ∀ i ∈ S, (c i)^2=1-(d i)^2/4)
    (ha : ∑ i ∈ S, d i*a i = 0) (hb : ∑ i ∈ S, d i*b i = 0) :
    b nu*(∑ i ∈ S, (c i)^2*d i*a i) -
    a nu*(∑ i ∈ S, (c i)^2*d i*b i) =
      (a nu*(∑ i ∈ S, (d i)^3*b i)-b nu*(∑ i ∈ S, (d i)^3*a i))/4 := by
  exact gauge_polarization _ _ _ _ _ _ (weighted_transverse S d c a hc ha) (weighted_transverse S d c b hc hb)

-- Linear Wick color factor: exact trace of product tensor with a trace-zero adjoint generator.
theorem color_trace_zero {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (hg : ∑ j ∈ T, g j=0) :
    ∑ i ∈ S, ∑ j ∈ T, f i*g j=0 := by
  simp_rw [← Finset.mul_sum,hg,mul_zero]
  simp

-- Pure gauge transverse longitudinal correction is annihilated by the free quadratic K.
theorem longitudinal_null (norm2 dot : ℝ) (h : dot=norm2) (d : ℝ) :
    norm2*d-d*dot=0 := by rw [h]; ring

/-- Exact ordered adjoint transport remainder following [P,X]=[F,X]. -/
theorem ordered_remainder {R : Type*} [Ring R] (P Pinv X F : R)
    (h : P*X-X*P=F*X-X*F) (h1 : P*Pinv=1) :
    P*X*Pinv-X - (F*X-X*F) =
      (F*X-X*F)*(Pinv-1) := by
  calc
    _ = (P*X-X*P)*Pinv-(F*X-X*F) := by
      rw [sub_mul, mul_assoc X P Pinv, h1, mul_one]
    _ = _ := by rw [h]; noncomm_ring

theorem inverse_defect {R : Type*} [Ring R] (T Tin D A : R)
    (h : T*Tin=1) (h2 : Tin*T=1) :
    (-Tin*D*Tin) - (A*Tin-Tin*A) = -Tin*(D-(A*T-T*A))*Tin := by
  have h3 : Tin*(A*T)*Tin=Tin*A := by
    rw [← mul_assoc Tin A T, mul_assoc (Tin*A) T Tin, h, mul_one]
  have h4 : Tin*(T*A)*Tin=A*Tin := by
    rw [← mul_assoc Tin T A,h2,one_mul]
  calc
    _ = -Tin*D*Tin - (Tin*(T*A)*Tin-Tin*(A*T)*Tin) := by rw [h3,h4]
    _ = _ := by noncomm_ring

#print axioms clover_second_average
#print axioms mismatch
#print axioms mismatch_price
#print axioms weighted_transverse
#print axioms gauge_polarization
#print axioms gauge_vertex_identity
#print axioms color_trace_zero
#print axioms longitudinal_null
#print axioms ordered_remainder
#print axioms inverse_defect
end D06R128WardVertex
