import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Exact finite algebra for period reweighting and the electric growth factor.
   No path-integral or infinite-dimensional spectral assertion is formalized. -/
namespace D06ElasticThermalReader184
open scoped BigOperators

theorem thermal_covariance {ι : Type*} (s : Finset ι) (p w b : ι → ℚ)
    (hb : (∑ i ∈ s, p i * b i) = 0) :
    (∑ i ∈ s, p i * (w i - 1) * b i) = ∑ i ∈ s, p i * w i * b i := by
  calc
    _ = ∑ i ∈ s, (p i * w i * b i - p i * b i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, hb, sub_zero]

theorem likelihood_variance (z z1 z2 : ℚ) (hz : z ≠ 0) (h1 : z1 ≠ 0) :
    (z2/z)/(z1/z)^2-2*(z1/z)/(z1/z)+1 = z*z2/z1^2-1 := by
  field_simp
  ring

theorem elastic_block_split (a b c d : ℚ) :
    a^2+b^2+c^2+d^2 =
    2*((a+d)/2)^2+(a-(a+d)/2)^2+(d-(a+d)/2)^2+b^2+c^2 := by ring

theorem electric_growth_factor (n k : ℚ) (hn : 1 ≤ n) (hk : 0 ≤ k) :
    n*(n-1) ≤ (n+k)*(n+k-1) := by
  have hkn : 0 ≤ k*(n-1) := mul_nonneg hk (sub_nonneg.mpr hn)
  have hkn' : 0 ≤ k*(n+k) := mul_nonneg hk (by linarith)
  nlinarith

theorem ratio_prefactor (n b x : ℚ) :
    (2*(n-2)/b)*(4*n*(n-1)*x) = (4*(n-2)*(n-1))*(2*n*x/b) := by ring

theorem cubic_closed_word_factor (u du : ℚ) :
    (4*3:ℚ)*(du*u+u*du)=24*u*du := by ring

theorem local_additive_rescale (b u A A' : ℚ) :
    (b+24*u*A')-(b+24*u*A)=24*u*(A'-A) := by ring

#print axioms thermal_covariance
#print axioms likelihood_variance
#print axioms elastic_block_split
#print axioms electric_growth_factor
#print axioms ratio_prefactor
#print axioms cubic_closed_word_factor
#print axioms local_additive_rescale
end D06ElasticThermalReader184
