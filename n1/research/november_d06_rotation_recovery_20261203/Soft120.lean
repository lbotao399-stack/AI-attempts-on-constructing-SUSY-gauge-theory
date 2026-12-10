import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite algebra for the R120 genuine onsite scalar transfer. The Wilson
source sewing and the analytic spectral/thermodynamic estimates are in the note. -/
namespace D06.R120Soft
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open scoped BigOperators

theorem thermal_den (q z : K) :
    (1-q)^2+q*z=1-2*q*(1-z/2)+q^2 := by ring

omit [IsStrictOrderedRing K] in
theorem drop_clear (s x y : K) (hx : 0<s+x) (hy : 0<s+y) :
    1/(s+x)-1/(s+y)=(y-x)/((s+x)*(s+y)) := by
  field_simp [ne_of_gt hx, ne_of_gt hy]
  ring

theorem clock_drop_nonneg (c s x y : K) (hc : 0≤c)
    (hx : 0<s+x) (hy : x≤y) :
    0≤c*((y-x)/((s+x)*(s+y))) := by
  exact mul_nonneg hc (div_nonneg (sub_nonneg.mpr hy)
    (mul_nonneg hx.le (by linarith)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem contact_cancels (c x y : K) : (c+x)-(c+y)=x-y := by ring

theorem band_price (w factor dx den : K) (hw : 0<w)
    (hf : w≤factor) (hdx : w^2≤dx)
    (hdpos : 0<den) (hd : den≤16*w^4) :
    1/(16*w)≤factor*dx/den := by
  apply (div_le_div_iff₀ (by positivity : (0:K)<16*w) hdpos).2
  have h : w*w^2≤factor*dx := mul_le_mul hf hdx (sq_nonneg _) (by linarith)
  calc
    1*den ≤ 16*w^4 := by simpa using hd
    _ = (w*w^2)*(16*w) := by ring
    _ ≤ (factor*dx)*(16*w) := mul_le_mul_of_nonneg_right h (by positivity)

theorem two_corners (l b c r : K) (hl : b≤l) (hr : r≤c) :
    b-c≤l-r := by linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem diagonal_telescope (a : ℕ → K) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a j-a (j+1)))=a 0-a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem face_sum_bound {ι : Type*} (S : Finset ι) (mass cost : ι → K)
    (h : ∀ j ∈ S, mass j ≤ cost j) :
    ∑ j ∈ S, mass j ≤ ∑ j ∈ S, cost j := Finset.sum_le_sum h

theorem exceptional_count {ι : Type*} (S : Finset ι) (cost : ι → K)
    (e : K) (h : ∀ j∈S, e≤cost j) :
    (S.card:K)*e≤∑ j∈S, cost j := by
  simpa [nsmul_eq_mul] using
    (Finset.sum_le_sum h : (∑ _j ∈ S, e) ≤ ∑ j ∈ S, cost j)

#print axioms thermal_den
#print axioms drop_clear
#print axioms clock_drop_nonneg
#print axioms contact_cancels
#print axioms band_price
#print axioms two_corners
#print axioms diagonal_telescope
#print axioms face_sum_bound
#print axioms exceptional_count
end D06.R120Soft
