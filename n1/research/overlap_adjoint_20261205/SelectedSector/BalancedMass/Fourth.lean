import BalancedMass.Transfer

/-! Normalize both real divisors at mass one. All coefficients then have nonnegative sign and the product is unchanged. -/
namespace XuGap.BalancedMass
noncomputable section
open scoped BigOperators

section
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {p q r s : ℝ[X]}
variable (m : ℝ) (a : 0 ≤ m) (u : m ≤ 1) (N : ℕ)

theorem normalized (f : Aligned q) (v : q.eval 1 * r.eval 1 = 1) :
    ∀ j, 0 ≤ (C (r.eval 1) * q).coeff j := by
  intro j
  rw [coeff_C_mul]
  have w := mul_nonneg (sq_nonneg (r.eval 1)) (f j)
  rw [pow_two,← mul_assoc,mul_assoc _ (r.eval 1) (q.eval 1),
    mul_comm (r.eval 1) (q.eval 1),v,mul_one] at w
  exact w

include a u in
theorem single (t : Stable p) (e : p.eval 1 = 1) (w : p = q*r) (d : q.natDegree ≤ N) :
    m^q.natDegree * q.eval 1 * r.eval 0 ∈ Set.Icc 0 (eval m (truncate N p)) := by
  have b := t q (by rw [w]; exact dvd_mul_right _ _)
  have c := t r (by rw [w]; exact dvd_mul_left _ _)
  have j : q.eval 1 * r.eval 1 = 1 := by rw [← eval_mul,← w,e]
  have h := normalized b j
  have i := normalized c ((mul_comm _ _).trans j)
  have g : (C (r.eval 1) * q) * (C (q.eval 1) * r) = p := by
    rw [mul_mul_mul_comm,mul_comm (C (r.eval 1)),← map_mul,j,map_one,one_mul,w]
  have z : eval 1 (C (r.eval 1) * q) = 1 := by
    rw [eval_mul,eval_C,mul_comm,j]
  have k := partial_lower h i q.natDegree m a u (natDegree_C_mul_le _ _) z
  have h₀ := i 0
  rw [coeff_zero_eq_eval_zero,eval_mul,eval_C] at h₀
  rw [g,eval_mul,eval_C,← mul_assoc] at k
  refine ⟨by rw [mul_assoc]; exact mul_nonneg (pow_nonneg a _) h₀,k.trans ?_⟩
  rw [MassPolynomial.evaluate,MassPolynomial.evaluate]
  have y := t p (dvd_refl _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
  intro l _ _
  have t' := y l
  rw [e,one_mul] at t'
  exact mul_nonneg t' (pow_nonneg a _)

end

/-! Split the divisor of a square into two divisors with degrees differing by at most two. Multiply the two normalized coefficient bounds. -/
section
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {p q r s : ℝ[X]}
variable (m : ℝ) (a : 0 ≤ m) (u : m ≤ 1) (N : ℕ)

def Estimate (p : ℝ[X]) (m L : ℝ) (N : ℕ) : Prop :=
  ∀ q r : ℝ[X], p=q*r → SmallFactors q → q.natDegree ≤ N →
    m^q.natDegree * q.eval 1 * r.eval 0 ∈ Set.Icc 0 L

theorem double {L : ℝ} (z : p ≠ 0) (h : Estimate p m L ((N+2)/2)) :
    Estimate (p*p) m (L*L) N := by
  intro q r b c d
  have qz := left_ne_zero_of_mul (show q*r ≠ 0 from b ▸ mul_ne_zero z z)
  obtain ⟨x,y,v,w,e,f,g⟩ := split_square z c (show q ∣ p*p from ⟨r,b⟩)
  have j : x*y ≠ 0 := e ▸ qz
  have x₀ := left_ne_zero_of_mul j
  have y₀ := right_ne_zero_of_mul j
  obtain ⟨i,t⟩ := v
  obtain ⟨k,u⟩ := w
  have v₁ := h x i t (inherit c (by rw [e]; exact dvd_mul_right _ _)) (by omega)
  have v₂ := h y k u (inherit c (by rw [e]; exact dvd_mul_left _ _)) (by omega)
  have eq : r = i*k := by
    apply mul_left_cancel₀ qz
    rw [← b,e,mul_mul_mul_comm,← t,← u]
  rw [e,eq,natDegree_mul x₀ y₀,pow_add,eval_mul,eval_mul,
    mul_mul_mul_comm (m^x.natDegree),
    mul_mul_mul_comm (m^x.natDegree * x.eval 1)]
  exact ⟨mul_nonneg v₁.1 v₂.1,mul_le_mul v₁.2 v₂.2 v₂.1 (v₁.1.trans v₁.2)⟩

end

/-! Two balanced splits control a divisor of the fourth power by the Pfaffian truncated at the indicated degree. -/
section
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {p q r s : ℝ[X]}
variable (m : ℝ) (a : 0 ≤ m) (u : m ≤ 1) (N : ℕ)

include a u in
theorem fourth (t : Stable p) (e : p.eval 1 = 1) (k : ℕ) :
    Estimate (p^4) m (eval m (truncate ((k+3)/2) p)^4) (2*k) := by
  have z : p ≠ 0 := by intro y; simp [y] at e
  have h : Estimate p m (eval m (truncate ((k+3)/2) p)) ((k+3)/2) :=
    fun _ _ w _ d => single m a u _ t e w d
  have g := double m (k+1) z h
  have j : (2*k+2)/2 = k+1 := by omega
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,pow_two,pow_two,pow_two,pow_two]
  exact double m (2*k) (mul_ne_zero z z) (by rwa [j])

end

end
end XuGap.BalancedMass
#print axioms XuGap.BalancedMass.normalized
#print axioms XuGap.BalancedMass.single
#print axioms XuGap.BalancedMass.Estimate
#print axioms XuGap.BalancedMass.double
#print axioms XuGap.BalancedMass.fourth
