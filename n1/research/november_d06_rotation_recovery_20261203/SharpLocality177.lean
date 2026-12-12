import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Abel

/- Finite algebra for the R177 locality and force calculations.
   No formalization of eigenvalue min-max, Jackson L¹ approximation,
   Haar integration, or physical Ward estimates is claimed. -/
namespace D06SharpLocality177

open scoped BigOperators

theorem abel_force (A F : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((A (k+1)-A k)*F (k+1) +
        A k*(F (k+1)-F k))) = A n*F n-A 0*F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem trace_increment_of_abel (A F : ℕ → ℚ) (n : ℕ)
    (ha : A n = 0) (h0 : A 0 = 0) :
    (∑ k ∈ Finset.range n, (A (k+1)-A k)*F (k+1)) =
      -(∑ k ∈ Finset.range n, A k*(F (k+1)-F k)) := by
  have h := abel_force A F n
  rw [Finset.sum_add_distrib,ha,h0,zero_mul,zero_mul,sub_self] at h
  linarith

theorem jackson_mass (n : ℕ) :
    3 * ((n : ℚ)^2 + 2 * (∑ k ∈ Finset.range n, (k : ℚ)^2)) =
      2*(n : ℚ)^3 + (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    calc
      _ = 3*((n : ℚ)^2 + 2*(∑ k ∈ Finset.range n,(k : ℚ)^2)) +
          (6*(n:ℚ)^2 + 6*(n:ℚ) + 3) := by ring
      _ = _ := by rw [ih]; ring

theorem closed_patch_half_distance (d₁ d₂ n : ℕ) (hs : d₁+d₂=n) :
    2*min d₁ d₂ ≤ n := by omega

theorem rebased_two_plane {V : Type*} [AddCommGroup V]
    (A B C D Rμ Rν : V)
    (hμ : Rμ= -C + D)
    (hν : Rν= -B - D) :
    (A - B) - Rμ = (A + C) + Rν := by
  rw [hμ,hν]
  abel

theorem mean_contrast (a b c j k l : ℚ) :
    let M := (a+b+c)/3
    let J := (j+k+l)/3
    a*j+b*k+c*l = (a+b+c)*J+(a-M)*(j-J)+(b-M)*(k-J)+(c-M)*(l-J) := by
  dsimp
  ring

theorem shell_region_width (x u v d : ℚ)
    (hu : x-d ≤ u) (hv : v ≤ x+d) : v-u ≤ 2*d := by linarith

theorem shell_error_balance (δ m Δ : ℚ) (hd : δ>0) (hm : m>0)
    (hΔ : Δ>0) (h : δ^4 * m^3 = Δ) :
    δ/Δ = 1/(m*δ)^3 := by
  apply (div_eq_div_iff (ne_of_gt hΔ) (pow_ne_zero _ (mul_ne_zero (ne_of_gt hm) (ne_of_gt hd)))).2
  calc
    _ = δ^4*m^3 := by ring
    _ = _ := by rw [h,one_mul]

#print axioms abel_force
#print axioms trace_increment_of_abel
#print axioms jackson_mass
#print axioms closed_patch_half_distance
#print axioms rebased_two_plane
#print axioms mean_contrast
#print axioms shell_region_width
#print axioms shell_error_balance
end D06SharpLocality177
