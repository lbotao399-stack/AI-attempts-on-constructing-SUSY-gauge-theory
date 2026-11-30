import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FrustratedStiffness

/-- Pay the exact improved scalar stiffness form. -/
theorem energy_coercive (q d w C_d C_E M p : ℝ)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (hcd : 0 ≤ C_d) (hce : 0 ≤ C_E * M)
    (hq : q ≤ C_d*d+C_E*M*w) :
    p*q ≤ (C_d+C_E*M*p)*(p*d+w) := by
  have h1 := mul_le_mul_of_nonneg_left hq hp
  have h2 := mul_nonneg hcd hw
  have h3 := mul_nonneg hce (mul_nonneg (sq_nonneg p) hd)
  nlinarith

/-- Summed local stiffness upper bound from both paid energy terms. -/
theorem stiffness_density (q d w C_d C_E M p B N : ℝ)
    (hp : 0 < p) (hcd : 0 ≤ C_d) (hce : 0 ≤ C_E*M)
    (hd : 0≤d) (hw : 0≤w)
    (hq : q≤C_d*d+C_E*M*w)
    (he : w+p*d≤B*p^2*N) :
    q ≤ (C_d+C_E*M*p)*B*p*N := by
  have hh := energy_coercive q d w C_d C_E M p hd hw hp.le hcd hce hq
  have hc : 0 ≤ C_d+C_E*M*p := by positivity
  apply (le_of_mul_le_mul_left ?_ hp)
  have hh' := mul_le_mul_of_nonneg_left he hc
  nlinarith

/-- Exact weighted square count in the local stiffness estimate. -/
theorem local_count (R2 E2 realSum pairSum ampSum Q : ℝ)
    (hr : realSum≤72*R2+8*E2)
    (hp : pairSum≤48*R2+96*E2)
    (ha : ampSum≤16*realSum)
    (hq : Q=realSum+pairSum+ampSum) :
    Q≤1272*R2+232*E2 := by linarith

/-- Path Cauchy for a finite scalar sum; apply coordinatewise and sum. -/
theorem path_cauchy {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card : ℝ)*∑ i ∈ s, (a i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1:ℝ)) a)

/-- Polarization geometry for finite averaged vector moments. -/
theorem dot_lower (A B D q z R : ℝ)
    (hA : 1-z≤A) (hB : 1-z≤B)
    (hD : D≤4*R^2*q) :
    (A+B-D)/2 ≥ 1-z-2*R^2*q := by linarith

/-- Explicit reserve for the finite length positive covariance. -/
theorem correlation_reserve (q z R : ℝ)
    (hz : z≤1/4) (hR : R^2*q≤1/8) :
    1-z-2*R^2*q ≥ 1/2 := by linarith

/-- Scope of the source-vector approximation: this is the scalar
absolute margin after the Cauchy error has been paid. -/
theorem source_error_reserve (u : ℝ) (hu : 0≤u) (hsmall : u≤1/1024) :
    2*Real.sqrt 2*Real.sqrt u+u ≤ 1/4 := by
  have hs : (Real.sqrt u)^2=u := Real.sq_sqrt hu
  have hn : 0≤Real.sqrt u := Real.sqrt_nonneg _
  have ht : Real.sqrt u≤1/32 := by nlinarith
  have h2 : Real.sqrt 2≤2 := by
    have hc : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hmul := mul_le_mul_of_nonneg_right h2 hn
  nlinarith

/-- The relative physical quartic coefficient extraction has twelve terms
with equal absolute prefactor. This proves the final scalar triangle reserve. -/
theorem quartic_triangle_reserve (L a2 c : ℝ)
    (hL : 0 < L) (ha : 0 < a2)
    (h : 1/8 ≤ 12*c/(4*L*a2)) :
    L*a2/24 ≤ c := by
  have hd : 0<4*L*a2 := by positivity
  have ht := (le_div_iff₀ hd).mp h
  nlinarith

/-- Unsigned three-covariance Wick identity at degree four, with the
canonical pairing signs represented by the explicit plus/minus pattern. -/
theorem wick_covariance_identity (m12 m34 m13 m24 m14 m23 e12 e13 e14 : ℝ) :
    e12-e13+e14-(m12*m34-m13*m24+m14*m23) =
    (e12-m12*m34)-(e13-m13*m24)+(e14-m14*m23) := by ring

#print axioms energy_coercive
#print axioms stiffness_density
#print axioms local_count
#print axioms path_cauchy
#print axioms dot_lower
#print axioms correlation_reserve
#print axioms source_error_reserve
#print axioms quartic_triangle_reserve
#print axioms wick_covariance_identity

end FrustratedStiffness
