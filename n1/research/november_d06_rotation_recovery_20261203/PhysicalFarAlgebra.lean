import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! R101 finite and scalar aspects of the original mass physical far estimates.
No assertion of physical mixing or of the analytic clock/Covariance hypotheses
is made by these Lean statements. -/
namespace D06PhysicalFar
open Finset

/-- Clock positivity with an arbitrary finite spectral bin. The input pointwise
lower bound l is supplied by exp(-th)>=exp(-2) on the selected gap bin. -/
theorem clockWindow {T I : Type*} (times : Finset T) (all bin : Finset I)
    (w : T → ℝ) (m : I → ℝ) (v : T → I → ℝ) (l : ℝ)
    (hsub : bin ⊆ all) (hw : ∀ t ∈ times, 0 ≤ w t)
    (hm : ∀ i ∈ all, 0 ≤ m i) (hv : ∀ t ∈ times, ∀ i ∈ all, 0 ≤ v t i)
    (hl : ∀ t ∈ times, ∀ i ∈ bin, l ≤ v t i) :
    (∑ t ∈ times, w t)*l*(∑ i ∈ bin, m i) ≤
      ∑ t ∈ times, w t*(∑ i ∈ all, v t i*m i) := by
  rw [mul_assoc, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hw t ht)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ bin, v t i*m i :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hl t ht i hi) (hm i (hsub hi)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => mul_nonneg (hv t ht i hi) (hm i hi))

/-- Exact Fourier character orthogonality on each cyclic direction,
conditional only on a true root-of-unity difference phase. -/
theorem cyclicSum (z : ℂ) (n : ℕ) (hz : z^n = 1) :
    (∑ j ∈ range n, z^j) = if z=1 then (n:ℂ) else 0 := by
  split
  next h => simp [h]
  next h =>
    have h' : (∑ j ∈ range n, z^j)*(z-1)=0 := by rw [geom_sum_mul,hz,sub_self]
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr h)

/-- For a nonzero momentum difference in any one of the three axes, the exact
normalized source matrix element vanishes. For matching differences it is
sqrt(N^3) times the site matrix element. s is the positive normalization root. -/
theorem projectedMode (n : ℕ) (x y z c : ℂ) (s : ℝ)
    (hs : s^2=(n:ℝ)^3) (hs' : 0 < s)
    (hx : x^n=1) (hy : y^n=1) (hz : z^n=1) :
    (((∑ j ∈ range n, x^j)*(∑ j ∈ range n, y^j)*(∑ j ∈ range n, z^j))*c) /
      (s:ℂ) = if x=1 ∧ y=1 ∧ z=1 then (s:ℂ)*c else 0 := by
  rw [cyclicSum x n hx,cyclicSum y n hy,cyclicSum z n hz]
  have hsC : (s:ℂ)^2 = (n:ℂ)^3 := by exact_mod_cast hs
  have hne : (s:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs'
  by_cases h1 : x=1 <;> by_cases h2 : y=1 <;> by_cases h3 : z=1 <;>
    simp [h1,h2,h3]
  apply (div_eq_iff hne).2
  calc
    (n:ℂ)*n*n*c = (n:ℂ)^3*c := by ring
    _ = (s:ℂ)*(s*c) := by rw [← hsC]; ring
    _ = (s:ℂ)*c*s := by ring

/-- The matching bin weight therefore has multiplier N^3, not N^6. -/
theorem projectedWeight (V s : ℝ) (c : ℂ) (h : s^2=V) (hs : 0 ≤ s) :
    ‖(s:ℂ)*c‖^2 = V*‖c‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,mul_pow,h]

theorem absFourierPairing {I : Type*} (T : Finset I) (w f : I → ℂ) (M : ℝ)
    (hf : ∀ i ∈ T, ‖f i‖ ≤ M) :
    ‖∑ i ∈ T, w i * f i‖ ≤ M*(∑ i ∈ T, ‖w i‖) := by
  calc
    _ ≤ ∑ i ∈ T, ‖w i*f i‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)

/-- At shell radius r, physical factor a^-2, fourth-order test,
four-dimensional shell volume, and inverse-r clock cutoff. -/
theorem softPhysicalPrice (a b k u L : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : a^2*b^7*k^3=u) :
    (a^(-2:ℤ))*(a*b)^4*b^4*(L/b)*k^3 = L*u := by
  rw [← hk,zpow_neg]
  field_simp

theorem calendarExponents (eps : ℚ) (he : 0 < eps) (he' : eps < 1/3) :
    (-2/3+eps:ℚ)+(7/3:ℚ)=5/3+eps ∧
    (5/3+eps:ℚ)<2 ∧ (3*eps:ℚ)>0 ∧
    (1/4+eps)*8-2>0 := by
  constructor
  · ring
  constructor <;> [linarith; constructor <;> linarith]

theorem ultrasoftCore (d : ℚ) (hd : 1/2 < d) (hd' : d < 1) :
    0 < 4*(1+d)-6 ∧ (1+d:ℚ)<2 := by constructor <;> linarith

/-- Fixed-volume and joint-volume thermal floors cannot be conflated. -/
theorem meshFloors (x q : ℝ) (h : x ≤ q) :
    q+x ≤ 2*q := by linarith

/-- Fourier sparse exception and true ultrasoft four-cell physical exponents. -/
theorem sparsePowers (eta : ℚ) (h : 0 < eta) :
    (-2+3:ℚ)=1 ∧ (-2+8*(1/4+eta):ℚ)>0 := by
  constructor <;> linarith

/-- Actual finite determinant replacement underlying the Fekete cardinal bound.
Coefficients are supplied by interpolation at original grid nodes, not a
continuum maximizer. -/
theorem cardinalBound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (j : n) (c : n → ℝ)
    (hdet : A.det ≠ 0)
    (hmax : |(A.updateRow j (∑ k, (c k) • A k)).det| ≤ |A.det|) :
    |c j| ≤ 1 := by
  rw [Matrix.det_updateRow_sum,smul_eq_mul,abs_mul] at hmax
  have hp : 0 < |A.det| := abs_pos.mpr hdet
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa [mul_comm] using hmax)

/-- Interpolation stability on the same finite grid. -/
theorem interpolationNorm {I : Type*} (T : Finset I) (c f : I → ℝ) (M : ℝ)
    (hc : ∀ i ∈ T, |c i| ≤ 1) (hf : ∀ i ∈ T, |f i| ≤ M) :
    |∑ i ∈ T, c i*f i| ≤ (T.card:ℝ)*M := by
  calc
    _ ≤ ∑ i ∈ T, |c i*f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ T, M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hc i hi) (abs_nonneg _)).trans
        (by simpa using hf i hi)
    _ = _ := by simp [nsmul_eq_mul]

/-- Telescope four arbitrary noncommuting linear/interpolation operators,
encoded in an arbitrary ring. No joint complex analyticity is assumed. -/
theorem fourAxisTelescope {R : Type*} [Ring R] (u v w x : R) :
    1-u*v*w*x = (1-u)+u*(1-v)+u*v*(1-w)+u*v*w*(1-x) := by
  noncomm_ring

theorem interpolationLoss (n : ℝ) (hn : 0 ≤ n) :
    (n+1)*(1+n+n^2+n^3) ≤ (n+1)^4 := by
  nlinarith only [sq_nonneg n, pow_nonneg hn 3,hn]

/-- Sixth finite difference: per spectral mode exponential e^-tau*h is x. -/
theorem sixthDifference (x r : ℝ) :
    r-6*r*x+15*r*x^2-20*r*x^3+15*r*x^4-6*r*x^5+r*x^6 = r*(1-x)^6 := by ring

/-- Positive compensation removes low-gap mass via the supplied
1-exp(-tau*h)<=tau*h inequality. -/
theorem compensation (u a h tau : ℝ) (hu : 0 ≤ u) (ha : 0 < a)
    (hh : 0 ≤ h) (ht : 0 ≤ tau) (hle : u ≤ tau*h) :
    (u/(h+a))^6 ≤ tau^6 := by
  have hd : 0 < h+a := by linarith
  apply pow_le_pow_left₀ (div_nonneg hu hd.le) _ _
  apply (div_le_iff₀ hd).2
  nlinarith only [hle,mul_nonneg ht ha.le]

theorem velocityCoefficient (s v : ℚ) :
    (3/32:ℚ)*(s^2-(s*v)^2)*(s*v)^2*s=(s^5/80)*((15/2:ℚ)*v^2*(1-v^2)) := by ring

theorem velocityMoments :
    (15/2:ℚ)*(1/3-1/5)=1 ∧ (15/2:ℚ)*(1/5-1/7)=3/7 ∧
    (11/60:ℚ)/80=11/4800 := by norm_num

#print axioms clockWindow
#print axioms cyclicSum
#print axioms projectedMode
#print axioms projectedWeight
#print axioms absFourierPairing
#print axioms softPhysicalPrice
#print axioms calendarExponents
#print axioms ultrasoftCore
#print axioms meshFloors
#print axioms sparsePowers
#print axioms cardinalBound
#print axioms interpolationNorm
#print axioms fourAxisTelescope
#print axioms interpolationLoss
#print axioms sixthDifference
#print axioms compensation
#print axioms velocityCoefficient
#print axioms velocityMoments
end D06PhysicalFar
