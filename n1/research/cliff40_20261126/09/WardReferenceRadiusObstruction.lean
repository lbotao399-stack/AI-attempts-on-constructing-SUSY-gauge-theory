import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace WardReferenceRadiusObstruction

/-- The determinant of i sigma dot u is the SUM, not difference,
of component squares. It is nonnegative for real components. -/
theorem pauli_det (x y z : ℂ) :
    (Complex.I*z)*(-Complex.I*z)-(Complex.I*x+y)*(Complex.I*x-y) = x^2+y^2+z^2 := by
  calc
    _ = -(Complex.I*Complex.I)*(z^2+x^2)+y^2 := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- The actual covariance floor controls a witnessed real linear form. -/
theorem floor_witness (κ c d s : ℝ) (hκ : 0<κ) (hc : 0<c)
    (hs : c^2≤s) (hd : κ*s≤d) : 0<κ*c^2 ∧ κ*c^2≤d := by
  exact ⟨mul_pos hκ (pow_pos hc _),(mul_le_mul_of_nonneg_left hs hκ.le).trans hd⟩

/-- The nonlocal inverse-column lower from the crossing row equation,
abstracting the singular value and operator norm inequalities. -/
theorem inverse_column_lower (M h eps : ℝ) (hM : 0<M) (hh : 0<h)
    (hbound : h*(1/M-eps)≤M*eps) : h/(M*(M+h))≤eps := by
  apply (div_le_iff₀ (mul_pos hM (add_pos hM hh))).2
  calc
    h = M*(h*(1/M)) := by field_simp
    _ ≤ M*(M*eps+h*eps) := mul_le_mul_of_nonneg_left (by linarith only [hbound]) hM.le
    _ = eps*(M*(M+h)) := by ring

/-- A sum of two chiral block products with norm lower guarantees one
individual chiral coefficient obeys half the lower. -/
theorem two_chiral_lower (a b d eps : ℝ) (h : d*eps≤a+b) : d*eps/2≤max a b := by
  have h1 : a≤max a b := le_max_left _ _
  have h2 : b≤max a b := le_max_right _ _
  linarith

/-- In the quotient modulo degree≥4, both positive degree-two factors
multiply to zero, so diagonal dressing preserves degree two. -/
theorem degree_two_unchanged {A : Type*} [Ring A] (dress off : A)
    (h : dress*off=0) : (1+dress)*off=off := by rw [add_mul,one_mul,h,add_zero]

/-- A necessary absolute tagged invoice cannot pass the strict gate
when the actual prescribed weight already exceeds its lower threshold. -/
theorem gate_obstruction (q rho d M h : ℝ)
    (hM : 0<M) (hh : 0<h) (_hd : 0<d)
    (hprice : rho^2*d*h/(2*M*(M+h))≤q)
    (hrad : 2*M*(M+h)≤rho^2*d*h) : ¬q<1 := by
  have hden : 0<2*M*(M+h) := mul_pos (mul_pos (by norm_num) hM) (add_pos hM hh)
  have hone : 1≤rho^2*d*h/(2*M*(M+h)) := (le_div_iff₀ hden).2 (by simpa using hrad)
  exact not_lt_of_ge (hone.trans hprice)

#print axioms pauli_det
#print axioms floor_witness
#print axioms inverse_column_lower
#print axioms two_chiral_lower
#print axioms degree_two_unchanged
#print axioms gate_obstruction
end WardReferenceRadiusObstruction
