import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace PointwiseMassTrace

/-- Expanding the squared coordinate differences given OᵀO=I. -/
theorem trace_defect_sq
    (a b c d e f g h i : ℝ)
    (h1 : a^2+d^2+g^2=1) (h2 : b^2+e^2+h^2=1) (h3 : c^2+f^2+i^2=1) :
    (a-1)^2+b^2+c^2+d^2+(e-1)^2+f^2+g^2+h^2+(i-1)^2 =
      -2*((a+e+i)-3) := by
  nlinarith [h1,h2,h3]

theorem two_defect (x y : ℝ) : 2*x*y≤x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem distance_reserve (s r d k a : ℝ) (h1 : 2*r≤s) (h2 : d≤s)
    (ha : 0≤a) (hb : a/2≤k) :
    a*r+(k-a/2)*d ≤ k*s := by
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0≤a/2 by linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0≤k-a/2 by linarith)
  linarith

theorem resolvent_two_defect {A : Type*} [Ring A] (R R₀ D : A)
    (hl : R-R₀ = -R₀*D*R) (hr : R-R₀ = -R*D*R₀) :
    R-R₀ = -R₀*D*R₀+R₀*D*R*D*R₀ := by
  have h : R = R₀ - R*D*R₀ := by
    calc
      R = (R-R₀)+R₀ := by abel
      _ = R₀ - R*D*R₀ := by rw [hr]; noncomm_ring
  calc
    R-R₀ = -R₀*D*R := hl
    _ = -R₀*D*(R₀-R*D*R₀) := congrArg (fun v => -R₀*D*v) h
    _ = -R₀*D*R₀+R₀*D*R*D*R₀ := by noncomm_ring

theorem finite_sym_weight {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (e : ι → ℝ)
    (hw : ∀ i j, 0≤w i j) (hs : ∀ i j, w i j=w j i) :
    (∑ i, ∑ j, w i j * e i * e j) ≤ ∑ i, ∑ j, w i j * e i ^ 2 := by
  have he : ∀ i j, 2 * (w i j * e i * e j) ≤ w i j * e i^2 + w i j * e j^2 := by
    intro i j
    have hh := mul_le_mul_of_nonneg_left (two_defect (e i) (e j)) (hw i j)
    nlinarith
  have hsum : (∑ i, ∑ j, 2*(w i j*e i*e j)) ≤ ∑ i, ∑ j, (w i j*e i^2+w i j*e j^2) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
  have hre : (∑ i, ∑ j, w i j*e j^2) = ∑ i, ∑ j, w i j*e i^2 := by
    rw [Finset.sum_comm]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hre] at hsum
  linarith

end PointwiseMassTrace
#print axioms PointwiseMassTrace.trace_defect_sq
#print axioms PointwiseMassTrace.two_defect
#print axioms PointwiseMassTrace.distance_reserve
#print axioms PointwiseMassTrace.resolvent_two_defect
#print axioms PointwiseMassTrace.finite_sym_weight
