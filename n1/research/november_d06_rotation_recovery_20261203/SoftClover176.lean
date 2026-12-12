import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Exact finite algebra used in R176. Not a formalization of the
   spectral-clipping analytic bounds, Haar, or the source hierarchy. -/
namespace D06SoftClover176

section Operator
variable {R : Type*} [Ring R]

theorem reverse_plaquette (K Ki T Ti : R) (h : Ki * K = 1) :
    Ki * (T * K * Ti * Ki) * K = Ki * T * K * Ti := by
  calc
    _ = (Ki * T * K * Ti) * (Ki * K) := by noncomm_ring
    _ = _ := by rw [h, mul_one]

theorem two_leaf_remainder (K Ki M Mi : R) (h : K * Ki = 1) :
    M * (K - 1) - Ki * Mi * K * (Ki - 1) =
      (M + Mi) * (K - 1) + (Ki - 1) * Mi * (K - 1) := by
  have h' : K * (Ki - 1) = -(K - 1) := by rw [mul_sub, h, mul_one, neg_sub]
  rw [mul_assoc (Ki * Mi) K, h']
  noncomm_ring

theorem skew_remainder (M Mi L Li : R) :
    ((M + Mi) * L + Li * Mi * L) -
      (Li * (Mi + M) + Li * M * L) =
    (M + Mi) * L - Li * (M + Mi) + Li * (Mi - M) * L := by
  noncomm_ring

theorem curvature_square (U Ui : R) (h : U * Ui = 1) :
    (1 - U) * (1 - Ui) = (1 - U) + (1 - Ui) := by
  calc
    _ = 1-U-Ui+U*Ui := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem endpoint_double_comm (T Ti B : R)
    (h₁ : T * Ti = 1) (h₂ : Ti * T = 1) :
    T * B * Ti + Ti * B * T - (B+B) =
      -(Ti * (T*B-B*T) - (T*B-B*T) * Ti) := by
  rw [mul_sub Ti, sub_mul _ _ Ti, ←mul_assoc Ti T B,
      mul_assoc B T Ti, h₁, h₂, one_mul, mul_one]
  noncomm_ring

theorem endpoint_profile (E Et B Bm Bp : R) :
    (E * (B + Bm) + Et * (Bp + B)) -
      ((E + Et) * B + (E + Et) * B) =
    E * (Bp + Bm - (B+B)) + (Et-E) * (Bp-B) := by
  noncomm_ring

theorem covariant_profile (E S T : R) :
    (E*S+S*E)*T - T*(E*S+S*E) =
    E * (S*T-T*S) + (S*T-T*S)*E +
      (E*T-T*E)*S + S*(E*T-T*E) := by noncomm_ring

end Operator

theorem rational_two_side (x r : ℚ) (h : r*(1+x)^2=x) :
    (1-4*r)*(1+x)^2=(1-x)^2 := by nlinarith [h]

theorem shell_term_bound (r c : ℚ) (p k : ℕ)
    (hr : 0 ≤ r) (h₁ : r ≤ 1) (hc : 0 ≤ c) :
    c*r^(p+k) ≤ c*r^p := by
  rw [pow_add, ←mul_assoc]
  calc
    _ ≤ (c*r^p)*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hr h₁) (mul_nonneg hc (pow_nonneg hr _))
    _ = _ := mul_one _

theorem mirrored_filter (q c : ℚ) :
    (q + (2*q-1)*c) + ((1-q) + (2*(1-q)-1)*c) = 1 := by ring

#print axioms mirrored_filter
#print axioms reverse_plaquette
#print axioms two_leaf_remainder
#print axioms skew_remainder
#print axioms curvature_square
#print axioms endpoint_double_comm
#print axioms endpoint_profile
#print axioms covariant_profile
#print axioms rational_two_side
#print axioms shell_term_bound
end D06SoftClover176
