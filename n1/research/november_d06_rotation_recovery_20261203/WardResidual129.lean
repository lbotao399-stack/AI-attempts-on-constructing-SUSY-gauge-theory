import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace D06R129WardResidual
open scoped BigOperators

/-- With H = δG₊, the two one-sided resolvent identities give the same twice-shifted expansion. -/
theorem twice_resolvent {A : Type*} [Ring A] (G Q H : A)
    (hl : G = Q + H*G) (hr : G = Q + G*H) : G = Q + H*Q + H*G*H := by
  calc
    G = Q + H*G := hl
    _ = Q + H*(Q + G*H) := by conv_lhs => rhs; rhs; rw [hr]
    _ = _ := by noncomm_ring

/-- The true exponential weight is a bounded perturbation in the shifted form coordinates. -/
theorem form_neumann_budget {x base perturb : ℝ}
    (hx : 0 ≤ x) (hp : perturb ≤ 1/2)
    (hh : x ≤ base + perturb*x) : x ≤ 2*base := by
  nlinarith [mul_le_mul_of_nonneg_right hp hx]

theorem form_resolvent_budget {b s δ g c : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (hg : 0 ≤ g) (hd1 : δ ≤ b*s) (hd2 : δ*g ≤ c) :
    1 + δ/s + δ^2*g/s ≤ 1 + b + b*c := by
  have h1 : δ/s ≤ b := (div_le_iff₀ hs).2 (by linarith)
  have h2 : δ*g ≥ 0 := mul_nonneg hd hg
  calc
    _ = 1+δ/s+(δ/s)*(δ*g) := by ring
    _ ≤ 1+b+b*c := by
      have hp := mul_le_mul h1 hd2 h2 hb
      linarith

/-- Traceless infinitesimal color action only sees the deviation of a closed transport. -/
theorem trace_traceless_loop {n : Type*} [Fintype n] [DecidableEq n]
    (A O : Matrix n n ℝ) (h : A.trace = 0) :
    (A*O).trace = (A*(O-1)).trace := by
  rw [mul_sub, mul_one, Matrix.trace_sub, h, sub_zero]

/-- Local chord and inverse-block-error Hölder exponents, plus a strictly summable band exponent. -/
theorem holder_prices :
    (1:ℚ)/3 + 1/15 = 1/(5/2) ∧ (1:ℚ)/10 + 1/(5/2) = 1/2 ∧ (0:ℚ)<1/30 := by norm_num

/-- Deterministic row and column counts, not decorrelation of the two coefficients. -/
theorem weighted_schur {ι : Type*} [Fintype ι] (chi : ι → ℝ)
    (K : ι → ι → ℝ) (a : ℝ) (hk : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, ∑ j, K i j ≤ a) (hc : ∀ j, ∑ i, K i j ≤ a) :
    ∑ i, ∑ j, chi i * chi j * K i j ≤ (∑ i, (chi i)^2)*a := by
  classical
  have hpoint (i j : ι) : chi i * chi j * K i j ≤
      ((chi i)^2*K i j + (chi j)^2*K i j)/2 := by
    have hh := mul_nonneg (sq_nonneg (chi i-chi j)) (hk i j)
    nlinarith
  have hrow : (∑ i, ∑ j, (chi i)^2*K i j) ≤ (∑ i, (chi i)^2)*a := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _))
  have hcol : (∑ i, ∑ j, (chi j)^2*K i j) ≤ (∑ j, (chi j)^2)*a := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _))
  calc
    _ ≤ ∑ i, ∑ j, ((chi i)^2*K i j + (chi j)^2*K i j)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = ((∑ i, ∑ j, (chi i)^2*K i j) + (∑ i, ∑ j, (chi j)^2*K i j))/2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- A positive finite thermal arc measured at growing separated lag bounds its actual low pair mass. -/
theorem low_thermal_arc {ι : Type*} [Fintype ι]
    (S : Finset ι) (w h : ι → ℝ) (t C B other : ℝ)
    (_ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) (ho : 0 ≤ other)
    (hlow : ∀ i ∈ S, t*h i ≤ C)
    (hobs : (∑ i, w i * Real.exp (-t * h i)) + other ≤ B) :
    (∑ i ∈ S, w i)*Real.exp (-C) ≤ B := by
  classical
  have hterm (i : ι) (hi : i ∈ S) : w i * Real.exp (-C) ≤ w i * Real.exp (-t*h i) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    exact Real.exp_le_exp.mpr (by linarith [hlow i hi])
  have hsub : ∑ i ∈ S, w i*Real.exp (-t*h i) ≤ ∑ i, w i*Real.exp (-t*h i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ =>
      mul_nonneg (hw i) (Real.exp_pos _).le)
  rw [Finset.sum_mul]; exact (Finset.sum_le_sum hterm).trans (hsub.trans (by linarith))
end D06R129WardResidual
#print axioms D06R129WardResidual.twice_resolvent
#print axioms D06R129WardResidual.form_neumann_budget
#print axioms D06R129WardResidual.form_resolvent_budget
#print axioms D06R129WardResidual.trace_traceless_loop
#print axioms D06R129WardResidual.holder_prices
#print axioms D06R129WardResidual.weighted_schur
#print axioms D06R129WardResidual.low_thermal_arc
