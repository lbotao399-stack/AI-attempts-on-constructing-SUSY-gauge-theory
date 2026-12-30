import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Actual physical variable norm scaling for the original U08
   projected measured carrier. The local weight is the exponential
   of the signed analytic scalar remainder from the same fitted
   Tangent/Return. No uniform ratio or arbitrary prefix replacement. -/
namespace OriginalActualVariableProductMul
open scoped BigOperators

theorem adjacent_product (a a' b b' w y y' : ℝ)
    (ha : 0<a) (ha' : 0<a') (hb : 0<b) (hb' : 0<b')
    (h : y' ≤ (a'/a)*(b/b')*w*y) :
    b'/a'*y' ≤ w*(b/a*y) := by
  calc
    b'/a'*y' ≤ (b'/a')*((a'/a)*(b/b')*w*y) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hb'.le ha'.le)
    _ = w*(b/a*y) := by field_simp

theorem finite_mult_product (y w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ j<N, 0≤w j)
    (h : ∀ j<N, y (j+1) ≤ w j*y j) :
    y N ≤ (∏ j ∈ Finset.range N,w j)*y 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hx := ih (fun j hj => hw j (Nat.lt_trans hj (Nat.lt_succ_self N)))
      (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    calc
      y (N+1) ≤ w N*y N := h N (Nat.lt_succ_self N)
      _ ≤ w N*((∏ j ∈ Finset.range N,w j)*y 0) :=
        mul_le_mul_of_nonneg_left hx (hw N (Nat.lt_succ_self N))
      _ = (∏ j ∈ Finset.range (N+1),w j)*y 0 := by
        rw [Finset.prod_range_succ]
        ring

theorem actual_variable_physical_product (a b w y : ℕ → ℝ) (N : ℕ) (D : ℝ)
    (ha : ∀ j, 0<a j) (hb : ∀ j, 0<b j) (hw : ∀ j<N, 0≤w j) (hy : 0≤y 0)
    (h : ∀ j<N, y (j+1) ≤ (a (j+1)/a j)*(b j/b (j+1))*w j*y j)
    (hbudget : (∏ j ∈ Finset.range N,w j)≤D) :
    y N ≤ D*(a N/a 0)*(b 0/b N)*y 0 := by
  let Y : ℕ → ℝ := fun j => b j/a j*y j
  have hstep : ∀ j<N, Y (j+1)≤w j*Y j := by
    intro j hj
    exact adjacent_product _ _ _ _ _ _ _ (ha j) (ha (j+1)) (hb j) (hb (j+1)) (h j hj)
  have hY0 : 0≤Y 0 := mul_nonneg (div_nonneg (hb 0).le (ha 0).le) hy
  have h' : Y N≤D*Y 0 :=
    (finite_mult_product Y w N hw hstep).trans (mul_le_mul_of_nonneg_right hbudget hY0)
  have hh := mul_le_mul_of_nonneg_left h' (div_nonneg (ha N).le (hb N).le)
  change a N/b N*(b N/a N*y N)≤a N/b N*(D*(b 0/a 0*y 0)) at hh
  have hl : a N/b N*(b N/a N*y N)=y N := by
    field_simp [(ha N).ne', (hb N).ne']
  have hr : a N/b N*(D*(b 0/a 0*y 0))=D*(a N/a 0)*(b 0/b N)*y 0 := by field_simp
  rwa [hl,hr] at hh

#print axioms adjacent_product
#print axioms finite_mult_product
#print axioms actual_variable_physical_product
end OriginalActualVariableProductMul


/- Actual flat transported mass-metric principal alias tail for
   original variable refinement (16:41:16). The first alias and
   remaining bare principal mode have their actual local positive
   floor. This proves no loss through an arbitrarily long variable
   chain with ratios at least three. Numerical alias formulas separate. -/
namespace OriginalActualVariableAliasTail
open scoped BigOperators

theorem principal_product_ge (d u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ j<N, 0≤u j ∧ u j≤1)
    (hd : ∀ j<N, 1-u j≤d j) :
    1-(∑ j ∈ Finset.range N,u j) ≤ ∏ j ∈ Finset.range N,d j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : 0≤∑ j ∈ Finset.range N,u j :=
      Finset.sum_nonneg (fun j hj => (hu j (Nat.lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self N))).1)
    have hd0 : ∀ j<N, 0≤d j := fun j hj =>
      (sub_nonneg.mpr (hu j (Nat.lt_trans hj (Nat.lt_succ_self N))).2).trans
        (hd j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    have hprod : 0≤∏ j ∈ Finset.range N,d j :=
      Finset.prod_nonneg (fun j hj => hd0 j (Finset.mem_range.mp hj))
    have h1 := ih (fun j hj => hu j (Nat.lt_trans hj (Nat.lt_succ_self N)))
      (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    have h2 : 0≤1-u N := sub_nonneg.mpr (hu N (Nat.lt_succ_self N)).2
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    calc
      1-((∑ j ∈ Finset.range N,u j)+u N) ≤
          (1-∑ j ∈ Finset.range N,u j)*(1-u N) := by
        nlinarith [mul_nonneg hs (hu N (Nat.lt_succ_self N)).1]
      _ ≤ (∏ j ∈ Finset.range N,d j)*(1-u N) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (∏ j ∈ Finset.range N,d j)*d N :=
        mul_le_mul_of_nonneg_left (hd N (Nat.lt_succ_self N)) hprod

theorem principal_geo_sum (N : ℕ) :
    (∑ j ∈ Finset.range N, ((1:ℝ)/9)^j) * (8/9) = 1-((1:ℝ)/9)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem actual_principal_tail_uniform (d u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ j<N, 0≤u j ∧ u j≤(1/4)*((1:ℝ)/9)^j)
    (hd : ∀ j<N, 1-u j≤d j) :
    (23:ℝ)/32 ≤ ∏ j ∈ Finset.range N,d j := by
  have hq : ∀ j : ℕ, ((1:ℝ)/9)^j ≤ 1 := by
    intro j
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hg := principal_product_ge d u N (fun j hj => ⟨(hu j hj).1,
    (hu j hj).2.trans (by nlinarith [hq j])⟩) hd
  have hsum : (∑ j ∈ Finset.range N,u j) ≤
      ∑ j ∈ Finset.range N,(1/4)*((1:ℝ)/9)^j :=
    Finset.sum_le_sum (fun j hj => (hu j (Finset.mem_range.mp hj)).2)
  rw [← Finset.mul_sum] at hsum
  have hgeo := principal_geo_sum N
  have hpow : 0≤((1:ℝ)/9)^N := pow_nonneg (by norm_num) _
  linarith

theorem actual_principal_alias_path (d u : ℕ → ℝ) (N : ℕ) (c first : ℝ)
    (hc : 0≤c) (hf : c≤first)
    (hu : ∀ j<N, 0≤u j ∧ u j≤(1/4)*((1:ℝ)/9)^j)
    (hd : ∀ j<N, 1-u j≤d j) :
    c*((23:ℝ)/32) ≤ first*(∏ j ∈ Finset.range N,d j) := by
  have h := actual_principal_tail_uniform d u N hu hd
  have hp : 0≤∏ j ∈ Finset.range N,d j := by linarith
  calc
    c*(23/32:ℝ) ≤ c*(∏ j ∈ Finset.range N,d j) := mul_le_mul_of_nonneg_left h hc
    _ ≤ first*(∏ j ∈ Finset.range N,d j) := mul_le_mul_of_nonneg_right hf hp

#print axioms principal_product_ge
#print axioms principal_geo_sum
#print axioms actual_principal_tail_uniform
#print axioms actual_principal_alias_path
end OriginalActualVariableAliasTail
