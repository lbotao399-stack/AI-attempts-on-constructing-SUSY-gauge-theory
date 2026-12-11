import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace D06HodgeSplit141

/-- Squared leading mixed-form factor after the literal Hodge clock change. -/
theorem leadingMultiplierSq (a r R L β ln : ℝ)
    (hR : R ≠ 0) (hβ : β ≠ 0) (hln : ln ≠ 0) :
    a^4*R^8*L^6*(r^2/(β*R^2*ln))^3 =
      (a^2*r^3)^2 * R^2*L^6/(β*ln)^3 := by
  field_simp [hR,hβ,hln]

/-- Exact secondary interpolation-cost scaling. -/
theorem gridMultiplier (a r R L β ln M N : ℝ)
    (hR : R ≠ 0) (hβ : β ≠ 0) (hln : ln ≠ 0) (hN : N ≠ 0) :
    a^2*R^5*L^4*(r^2/(β*R^2*ln))^2*M/N =
      (a^2*r^4/N)*R*L^4*M/(β*ln)^2 := by
  field_simp [hR,hβ,hln,hN]

/-- The strict negative beta exponent for the worst selected prefactor. -/
theorem selectedExponent (η : ℚ) (hη : 0 < η) :
    -(15/32:ℚ) - 3*η + 2 - 3 + 15/16 + 1/2 = -1/32 - 3*η ∧
    -1/32 - 3*η < 0 := by constructor <;> linarith

/-- Polynomial grid remainder on either power-law physical calendar. -/
theorem gridExponent (p : ℚ) (hp : p ≤ 1) :
    (2/3:ℚ)*p - 1 ≤ -(1/3:ℚ) := by linarith

/-- The three terms after the upper cube integral and its endpoint prices,
stated as a polynomial inequality with nonnegative abstract quantities. -/
theorem integratedBound (b₀ b₁ t s m d l : ℝ) (hs : 0 ≤ s)
    (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁) (hm : 0 ≤ m)
    (hq₀ : b₀ ≤ s*m) (hq₁ : b₁ ≤ d+m*l) (hst : s*s=t) :
    s*b₀^2+t*b₀*b₁ ≤ (s*t)*(m^2+m*d+m^2*l) := by
  have hb : b₀^2 ≤ (s*m)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq₀) (show 0 ≤ s*m+b₀ by positivity)]
  have hmul : b₀*b₁ ≤ s*m*(d+m*l) := by
    exact mul_le_mul hq₀ hq₁ h₁ (mul_nonneg hs hm)
  rw [← hst]
  calc
    s*b₀^2+s*s*b₀*b₁ ≤ s*(s*m)^2+s*s*(s*m*(d+m*l)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb hs)
        (by rw [mul_assoc (s*s) b₀ b₁]; exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hs hs))
    _ = s*(s*s)*(m^2+m*d+m^2*l) := by ring

/-- Weighted heat time moment of a single actual bare gradient spectral atom:
the Laplace-time factors are 1/(2x) and 1/(2x)^2 respectively. -/
theorem spectralMomentFactors (x w : ℝ) (hx : x ≠ 0) :
    w*x/(2*x)=w/2 ∧ w*x^2/(2*x)^2=w/4 := by
  constructor
  · field_simp [hx]
  · field_simp [hx]
    ring

#print axioms spectralMomentFactors
#print axioms leadingMultiplierSq
#print axioms gridMultiplier
#print axioms selectedExponent
#print axioms gridExponent
#print axioms integratedBound
end D06HodgeSplit141
