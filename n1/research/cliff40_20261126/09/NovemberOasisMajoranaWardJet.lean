import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace NovemberOasisMajoranaWardJet

/-- Ordered mixed coefficient of exp(sB)exp(-tA) minus its inverse. -/
theorem mixed_commutator {R : Type*} [Ring R] (A B : R) :
    -(B*A)-(-(A*B))=A*B-B*A := by noncomm_ring

/-- The actual donor permits error in its candidate first derivative:
the derivative lower is paid by v AND scaled remainder w*s. -/
theorem first_jet_lower (c v w s : ℝ)
    (h : c≤v+w*s) : c-v≤w*s := by linarith

/-- A scaled second derivative in the donor remainder has no small
radius gain after dividing its prescribed s² tariff. -/
theorem second_jet_lower (s d w : ℝ) (hs : 0<s)
    (h : s^2*d≤w*s^2) : d≤w := by
  exact le_of_mul_le_mul_right (by simpa only [mul_comm] using h) (pow_pos hs 2)

/-- The third derivative costs precisely one residual s under the
donor's second-order jet tariff. -/
theorem third_jet_lower (s d w : ℝ) (hs : 0<s)
    (h : s^3*d≤w*s^2) : s*d≤w := by
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  calc
    s*d*s^2 = s^3*d := by ring
    _ ≤ _ := h

/-- Use z=beta_F^(1/16): the physical coupling g=2*z^-8 and donor
eaves U=z^-7. Quadratic subtraction fails; cubic subtraction gains. -/
theorem physical_cubic_scale (z : ℝ) (hz : 0<z) :
    ((z^7)⁻¹)/(2*(z^8)⁻¹)=z/2 := by field_simp

theorem residual_jet_scale (z : ℝ) (hz : 0<z) :
    ((z^7)⁻¹)^2/(2*(z^8)⁻¹)=((z^6)⁻¹)/2 := by field_simp

theorem residual_value_scale (z : ℝ) (hz : 0<z) :
    ((z^7)⁻¹)^4/(2*(z^8)⁻¹)=((z^20)⁻¹)/2 := by field_simp

/-- Exact full compact algebraic restoration; not dropping the cold
complement or the original low jets. -/
theorem cutoff_restore {R : Type*} [Ring R] (c T T1 T2 T3 : R) :
    c*(T1+T2+T3)+c*(T-T1-T2-T3)+(1-c)*T=T := by noncomm_ring

theorem plateau_restore {R : Type*} [Ring R] (c T : R) (hc : c=1) :
    (1-c)*T=0 := by simp [hc]

#print axioms mixed_commutator
#print axioms first_jet_lower
#print axioms second_jet_lower
#print axioms third_jet_lower
#print axioms physical_cubic_scale
#print axioms residual_jet_scale
#print axioms residual_value_scale
#print axioms cutoff_restore
#print axioms plateau_restore
end NovemberOasisMajoranaWardJet
