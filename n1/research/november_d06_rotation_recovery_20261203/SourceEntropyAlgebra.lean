import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite scalar algebra used in the lifted source/observation proof. The
chessboard, analytic pressure, entropy and locality inputs are not axioms here. -/
namespace SourceEntropyAlgebra

-- Local three-alternative upper envelope; W is the *upper* unmarked
-- factor, not a lower bound on a signed local partition function.
theorem marked_envelope (W v ρ : ℝ) (h : v ≤ ρ*W) :
    W+v+v ≤ W*(1+2*ρ) := by linarith [show W*(1+2*ρ)=W+2*(ρ*W) by ring]

theorem envelope_product {ι : Type*} (s : Finset ι) (W : ι → ℝ) (q : ℝ) :
    (∏ i ∈ s, W i*(1+2*q)) = (∏ i ∈ s, W i)*(1+2*q)^s.card := by
  rw [Finset.prod_mul_distrib]
  simp

-- All selected integral directions have bounded *averaged* second
-- derivative; finite scalar estimate for the pressure Taylor remainder.
theorem taylor_area (u A J : ℝ) (hu : 0 ≤ u) (hJ : J ≤ 2*u*A) :
    u*J ≤ 2*A*u^2 := by
  calc
    _ ≤ u*(2*u*A) := mul_le_mul_of_nonneg_left hJ hu
    _ = _ := by ring

theorem path_hessian (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

-- Exact optimization at h=delta/(2*B).
theorem optimum (d B : ℝ) (hB : B ≠ 0) :
    d*(d/(2*B))-B*(d/(2*B))^2 = d^2/(4*B) := by field_simp; ring

theorem entropy_price (energy B D err : ℝ) (hB : 0 < B)
    (h : energy/(4*B) ≤ D+err) : energy ≤ 4*B*(D+err) := by
  have hp : 0 < 4*B := by linarith
  have ha := (div_le_iff₀ hp).mp h
  linarith [show (D+err)*(4*B)=4*B*(D+err) by ring]

theorem admissible_probe (d B c β : ℝ) (hB : 0 < B) (hβ : 0 < β)
    (hc : β*|d| ≤ 2*B*c) : |d|/(2*B) ≤ c/β := by
  apply (div_le_div_iff₀ (by linarith) hβ).mpr
  simpa [mul_comm, mul_left_comm, mul_assoc] using hc

theorem rare_weight (p d : ℝ) : (p*d)^2=p^2*d^2 := by ring

theorem rare_vector {ι : Type*} (s : Finset ι) (p : ℝ) (d : ι → ℝ) :
    ∑ i ∈ s, (p*d i)^2 = p^2*(∑ i ∈ s, (d i)^2) := by
  simp only [mul_pow, Finset.mul_sum]

theorem test_trace {ι : Type*} (s : Finset ι) (w L : ι → ℝ) (U : ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ U) (hL : ∀ i ∈ s, 0 ≤ L i) :
    ∑ i ∈ s, |w i| * L i ≤ U*∑ i ∈ s, L i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (hL i hi)

-- Delta here denotes the positive tolerance a^epsilon.
theorem physical_entropy_budget (a P β s t δ : ℝ) (ha : a ≠ 0) (hP : P ≠ 0)
    (h : β^2*(s*t^4) = a^2*δ*P^4) :
    β^2*(s*t^4)/(a^2*P^4)=δ := by rw [h]; field_simp

theorem general_joint_exponent (e : ℚ) :
    (-2+e+15/2)/4=11/8+e/4 := by ring

theorem separated_joint_exponent (e : ℚ) :
    (-2+e+7)/4=5/4+e/4 := by ring

theorem variational_square (x g : ℝ) : 2*x*g-g^2 ≤ x^2 := by
  nlinarith [sq_nonneg (x-g)]

theorem trace_derivative_sign (u a b : ℝ) :
    2*(u*a)*(u*b)≤u^2*(a^2+b^2) := by nlinarith [sq_nonneg (u*a-u*b)]

-- Dimensionless diagonal window for logarithmic Taylor divided differences.
theorem short_window (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (h : x*d ≤ 1) :
    x * min (d^2) (1/x^2) ≤ d := by
  calc
    _ ≤ x*d^2 := mul_le_mul_of_nonneg_left (min_le_left _ _) hx
    _ = (x*d)*d := by ring
    _ ≤ 1*d := mul_le_mul_of_nonneg_right h hd
    _ = _ := one_mul d

theorem long_window (x d : ℝ) (hx : 0 < x) (h : 1 ≤ x*d) :
    x * min (d^2) (1/x^2) ≤ d := by
  calc
    _ ≤ x*(1/x^2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hx.le
    _ = 1/x := by field_simp
    _ ≤ d := (div_le_iff₀ hx).2 (by linarith [mul_comm d x])

theorem separated_abscissae (x y : ℝ) (h : 2*x ≤ y) :
    (x+y) ≤ 3*(y-x) := by linarith

end SourceEntropyAlgebra

#print axioms SourceEntropyAlgebra.marked_envelope
#print axioms SourceEntropyAlgebra.envelope_product
#print axioms SourceEntropyAlgebra.taylor_area
#print axioms SourceEntropyAlgebra.path_hessian
#print axioms SourceEntropyAlgebra.optimum
#print axioms SourceEntropyAlgebra.entropy_price
#print axioms SourceEntropyAlgebra.admissible_probe
#print axioms SourceEntropyAlgebra.rare_weight
#print axioms SourceEntropyAlgebra.rare_vector
#print axioms SourceEntropyAlgebra.test_trace
#print axioms SourceEntropyAlgebra.physical_entropy_budget
#print axioms SourceEntropyAlgebra.general_joint_exponent
#print axioms SourceEntropyAlgebra.separated_joint_exponent
#print axioms SourceEntropyAlgebra.variational_square
#print axioms SourceEntropyAlgebra.trace_derivative_sign

#print axioms SourceEntropyAlgebra.short_window
#print axioms SourceEntropyAlgebra.long_window
#print axioms SourceEntropyAlgebra.separated_abscissae
