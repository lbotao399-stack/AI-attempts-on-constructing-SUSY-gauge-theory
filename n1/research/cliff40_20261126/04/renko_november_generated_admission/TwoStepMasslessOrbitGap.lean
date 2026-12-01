import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace TwoStepMasslessOrbitGap

def det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem det_plus_identity {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    det3 (1+a) b c d (1+e) f g h (1+i) =
      1+(a+e+i)+(a*e-b*d+a*i-c*g+e*i-f*h)+det3 a b c d e f g h i := by
  unfold det3
  ring

theorem cap_tariff (N Z Pcap P lo hi a : ℝ)
    (hZ : 0 < Z) (_hP : 0 < P) (hlo : 0 ≤ lo) (hhi : 0 < hi)
    (ha : 0 ≤ a) (hN : lo*Pcap ≤ N) (hden : Z ≤ hi*P)
    (hcap : a*P ≤ Pcap) : a*lo/hi ≤ N/Z := by
  apply (div_le_div_iff₀ hhi hZ).2
  have h₁ := mul_le_mul_of_nonneg_left hcap hlo
  have h₂ := mul_le_mul_of_nonneg_left hden (mul_nonneg ha hlo)
  have h₃ := mul_le_mul_of_nonneg_right (h₁.trans hN) hhi.le
  nlinarith

theorem root_energy (v s t C1 C2 : ℝ)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : 0 ≤ C1) (h2 : 0 ≤ C2)
    (h : v ≤ C1*s+C2*t) :
    v^2 ≤ 2*C1^2*s^2+2*C2^2*t^2 := by
  have hp : 0 ≤ C1*s+C2*t := by positivity
  have hh := mul_le_mul h h hv hp
  nlinarith [sq_nonneg (C1*s-C2*t)]

theorem gap_from_energy (v s t C1 C2 K : ℝ)
    (_hs : 0 ≤ s) (_ht : 0 ≤ t)
    (h1 : 2*C1^2 ≤ K) (h2 : 4*C2^2 ≤ K)
    (h : v^2 ≤ 2*C1^2*s^2+2*C2^2*t^2) :
    v^2 ≤ K*(s^2+t^2/2) := by
  have hA := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
  have hB := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  nlinarith

theorem expectation_floor (P d x : ℝ) (hP : 0 ≤ P) (hd : 0 ≤ d)
    (h : P*d ≤ x) : 0 ≤ x := (mul_nonneg hP hd).trans h

theorem two_color_sum (x a b : ℝ) (h1 : a ≤ x) (h2 : b ≤ x) :
    (a+b)/2 ≤ x := by linarith

theorem fixed_composition_weights :
    (3:ℝ)^4 * 3^4 / (3^5) = 27 := by norm_num

#print axioms det_plus_identity
#print axioms cap_tariff
#print axioms root_energy
#print axioms gap_from_energy
#print axioms expectation_floor
#print axioms two_color_sum
#print axioms fixed_composition_weights
end TwoStepMasslessOrbitGap