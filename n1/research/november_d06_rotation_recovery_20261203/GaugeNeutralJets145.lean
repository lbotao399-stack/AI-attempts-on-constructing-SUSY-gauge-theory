import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06GaugeNeutralJets145

/-- Vertical number on exterior degree two, formulated for two commuting
projection slots before antisymmetrization. -/
theorem degreeTwo {R : Type*} [Ring R] (p q : R)
    (hp : p*p=p) (hq : q*q=q) (hc : p*q=q*p) :
    (p+q)*(p+q)=p+q+2*(p*q) := by
  calc
    (p+q)*(p+q)=p*p+p*q+q*p+q*q := by noncomm_ring
    _=p+q+2*(p*q) := by rw [hp,hq,←hc]; noncomm_ring

/-- The wholly horizontal slots annihilate the vertical-degree operator. -/
theorem horizontalAnnihilator {R : Type*} [Ring R] (p q : R)
    (hp : p*p=p) (hq : q*q=q) (hc : p*q=q*p) :
    (1-p)*(1-q)*(p+q)=0 := by
  have h : (1-q)*p=p*(1-q) := by
    calc
      (1-q)*p = p-q*p := by noncomm_ring
      _ = p-p*q := by rw [←hc]
      _ = p*(1-q) := by noncomm_ring
  have h1 : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h2 : (1-q)*q=0 := by rw [sub_mul,one_mul,hq,sub_self]
  calc
    (1-p)*(1-q)*(p+q) = (1-p)*((1-q)*p)+(1-p)*((1-q)*q) := by noncomm_ring
    _ = ((1-p)*p)*(1-q)+(1-p)*((1-q)*q) := by rw [h,mul_assoc]
    _ = 0 := by rw [h1,h2,zero_mul,mul_zero,zero_add]

/-- The entire tested vertical energy is controlled by Young's inequality;
the nonnegative extra vertical derivative is not discarded before absorption. -/
theorem relativeAbsorb (A b r m E err : ℝ)
    (hA : 0 < A)
    (h : A*m^2+E ≤ b*r*m+err) :
    A*m^2/2+E ≤ b^2*r^2/(2*A)+err := by
  have hs : 0 ≤ (A*m-b*r)^2 := sq_nonneg _
  have hy : b*r*m ≤ A*m^2/2+b^2*r^2/(2*A) := by
    have hp : 0 < 2*A := by positivity
    have ht : b*r*m - A*m^2/2 ≤ b^2*r^2/(2*A) := by
      apply (le_div_iff₀ hp).2
      nlinarith [hs]
    linarith
  linarith

/-- Same energy comparison after completing the Hodge cross term. -/
theorem projectedEnergy (h hp hv cross pen : ℝ)
    (hid : hp = h - 2*cross + pen + hv) :
    hp-h = -2*cross+pen+hv := by linarith

/-- The rough-gradient cost of the improved vertical norm is no larger
than the relative derivative energy if A >= beta^2. -/
theorem roughPrice (A beta : ℝ) (hA : 0 < A)
    (h : beta^2 ≤ A) : beta^4/A^2 ≤ beta^2/A := by
  have ha2 : 0 < A^2 := by positivity
  apply (div_le_iff₀ ha2).2
  have he : beta^2/A*A^2 = beta^2*A := by field_simp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg beta)]

/-- Degree-one dual residual inherits the improved By size. -/
theorem curvaturePrice (A beta t e err : ℝ)
    (hb : 0 ≤ beta) (ht : t ≤ beta/A*e+err) :
    beta*t ≤ beta^2/A*e+beta*err := by
  calc
    beta*t ≤ beta*(beta/A*e+err) := mul_le_mul_of_nonneg_left ht hb
    _ = _ := by ring

/-- Finite source size and interpolation radius guard. -/
theorem noAlias (N R i j : ℤ) (hN : 2*R < N)
    (hi : -R ≤ i ∧ i ≤ R) (hj : -R ≤ j ∧ j ≤ R)
    (hk : i-j = N) : False := by omega

#print axioms degreeTwo
#print axioms horizontalAnnihilator
#print axioms relativeAbsorb
#print axioms projectedEnergy
#print axioms roughPrice
#print axioms curvaturePrice
#print axioms noAlias
end D06GaugeNeutralJets145
