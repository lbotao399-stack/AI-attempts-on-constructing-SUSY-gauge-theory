import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset
namespace XuGap.NativeSchwartz
noncomputable def originalU05ThinHeatPolynomial851 (k : ℕ) (x : ℝ) : ℝ :=
  x * ∑ n ∈ range k, ((1-x^2)/2)^n

theorem originalU05ThinHeatPolynomial_pos851 (k : ℕ) (hk : 0 < k)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ originalU05ThinHeatPolynomial851 k x := by
  have hb : 0 ≤ (1-x^2)/2 := by nlinarith
  have hsum : 1 ≤ ∑ n ∈ range k, ((1-x^2)/2)^n := by
    have hmem : 0 ∈ range k := mem_range.mpr hk
    have h := single_le_sum (f := fun n : ℕ => ((1-x^2)/2)^n)
        (fun n _ => pow_nonneg hb n) hmem
    simpa only [pow_zero] using h
  simpa only [originalU05ThinHeatPolynomial851,mul_one] using mul_le_mul_of_nonneg_left hsum hx

theorem originalU05ThinHeatPolynomial_geom851 (k : ℕ) (x : ℝ) :
    (1+x^2)*originalU05ThinHeatPolynomial851 k x =
      2*x*(1-((1-x^2)/2)^k) := by
  let y : ℝ := (1-x^2)/2
  have h : (∑ n ∈ range k, y^n)*(1-y)=1-y^k := by
    have h := geom_sum_mul y k
    linarith
  rw [originalU05ThinHeatPolynomial851]
  change (1+x^2)*(x*∑ n ∈ range k, y^n)=2*x*(1-y^k)
  calc
    _ = 2*x*((∑ n ∈ range k, y^n)*(1-y)) := by dsimp [y]; ring
    _ = _ := by rw [h]
#print axioms originalU05ThinHeatPolynomial_pos851
#print axioms originalU05ThinHeatPolynomial_geom851
end XuGap.NativeSchwartz
