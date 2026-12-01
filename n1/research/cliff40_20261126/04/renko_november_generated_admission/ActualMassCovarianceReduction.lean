import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Finite algebra controls for actual_mass_covariance_reduction.md,
Issue #138 / C15, input d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a.
The actual probability, signed gap, operator norm, and gauge identities
are proved in the accompanying source review. This file checks algebra
and the geometric-tail and distance truncation constants only.
-/
namespace ActualMassCovarianceReduction

def telescope {R : Type*} [Ring R] (x y : R) : ℕ → R
  | 0 => 0
  | n+1 => (x-y)*y^n + x*telescope x y n

theorem ordered_telescope {R : Type*} [Ring R] (x y : R) (n : ℕ) :
    x^n-y^n = telescope x y n := by
  induction n with
  | zero => simp [telescope]
  | succ n ih =>
      rw [pow_succ' x, pow_succ' y, telescope, ← ih]
      noncomm_ring

theorem resolvent_difference {R : Type*} [Ring R]
    (r r0 m m0 : R) (h : r*m = 1) (h0 : m0*r0 = 1) :
    r-r0 = -r*(m-m0)*r0 := by
  calc
    r-r0 = r*(m0*r0)-(r*m)*r0 := by rw [h,h0]; noncomm_ring
    _ = _ := by noncomm_ring

theorem contraction_square (g : ℝ) :
    (1-g^2/200)^2-(1-2*(g/100)*g+100*(g/100)^2)=g^4/40000 := by
  ring

theorem tail_step (q : ℝ) (n : ℕ) :
    q^n*(1+(n:ℝ)*(1-q))-q^(n+1)*(1+((n+1:ℕ):ℝ)*(1-q)) =
    ((n+1:ℕ):ℝ)*(1-q)^2*q^n := by
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem tail_normalization (g u alpha q : ℝ)
    (hg : g*u=1) (ha : 100*alpha=g) (hq : 200*(1-q)=g^2) :
    alpha^2=4*u^2*(1-q)^2 := by
  have h1 : 100*alpha=u*g^2 := by
    calc
      100*alpha = g := ha
      _ = (g*u)*g := by rw [hg,one_mul]
      _ = u*g^2 := by ring
  have h2 : 100*alpha=200*u*(1-q) := by rw [h1, ← hq]; ring
  have h3 : alpha=2*u*(1-q) := by linarith only [h2]
  rw [h3]
  ring

theorem centered_covariance_constants (a s h err : ℝ)
    (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (he : err ≤ a^2*s^2*(8*h+16*h^2)) :
    err ≤ 24*a^2*s^2*h := by
  have h2 : h*h ≤ h := by
    simpa using mul_le_mul_of_nonneg_left h1 h0
  have h3 : 8*h+16*h^2 ≤ 24*h := by nlinarith only [h2]
  have h4 : 0 ≤ a^2*s^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    err ≤ a^2*s^2*(8*h+16*h^2) := he
    _ ≤ a^2*s^2*(24*h) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

theorem distance_cut (r : ℕ) :
    r ≤ 4*(r/4-1)+8 ∧ (4 ≤ r → 4*(r/4-1+1) ≤ r) := by
  omega

#print axioms ordered_telescope
#print axioms resolvent_difference
#print axioms contraction_square
#print axioms tail_step
#print axioms tail_normalization
#print axioms centered_covariance_constants
#print axioms distance_cut
end ActualMassCovarianceReduction
