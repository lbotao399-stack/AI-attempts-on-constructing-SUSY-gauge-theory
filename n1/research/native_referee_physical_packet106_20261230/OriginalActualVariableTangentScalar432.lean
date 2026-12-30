import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Original actual variable projected measured row scalar.
   w_j = r_j^-2 exp(z_j) β_(j+1)/β_j.
   Actual Tangent supplies sum log λ drift; original Return supplies
   literal shared W_hat endpoint and local remainder.
   This is exact finite native scalar budget, not an analytic
   all-array generation theorem. -/
namespace OriginalActualVariableTangentScalar
open scoped BigOperators

noncomputable def physicalWeight (r z b b' : ℝ) : ℝ :=
  (r*r)⁻¹ * Real.exp z * (b'/b)

theorem physical_weight_exp (r z b b' : ℝ)
    (hr : 0<r) (hb : 0<b) (hb' : 0<b') :
    physicalWeight r z b b' =
      Real.exp ((z-Real.log (r*r))+(Real.log b'-Real.log b)) := by
  unfold physicalWeight
  rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log (mul_pos hr hr),
    Real.exp_log hb', Real.exp_log hb]
  ring

theorem sum_adjacent (f : ℕ→ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f j-f (j+1))) = f 0-f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_adjacent_rev (f : ℕ→ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f (j+1)-f j)) = f N-f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem exp_finite_product (e : ℕ→ℝ) (N : ℕ) :
    (∏ j ∈ Finset.range N, Real.exp (e j)) = Real.exp (∑ j ∈ Finset.range N, e j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, Real.exp_add]

/-- Exact local Return identity on the same actual adjacent branch
    and actual Tangent running log product across every joint. -/
theorem actual_tangent_weight_budget (r z b lam q err : ℕ→ℝ) (N : ℕ)
    (B C E : ℝ) (hr : ∀ j,0<r j) (hb : ∀ j,0<b j)
    (hloc : ∀ j<N, z j-Real.log (r j*r j) =
      -Real.log (lam j)+2*(q j-q (j+1))+err j)
    (htan : Real.log (b N)-Real.log (b 0)-
      (∑ j ∈ Finset.range N, Real.log (lam j)) ≤ B)
    (hq : 2*(q 0-q N)≤C) (he : (∑ j ∈ Finset.range N, err j)≤E) :
    (∏ j ∈ Finset.range N, physicalWeight (r j) (z j) (b j) (b (j+1)))≤
      Real.exp (B+C+E) := by
  let d : ℕ→ℝ := fun j => (z j-Real.log (r j*r j))+(Real.log (b (j+1))-Real.log (b j))
  have hp : (∏ j ∈ Finset.range N, physicalWeight (r j) (z j) (b j) (b (j+1)))=
      ∏ j ∈ Finset.range N, Real.exp (d j) := by
    apply Finset.prod_congr rfl
    intro j _
    exact physical_weight_exp _ _ _ _ (hr j) (hb j) (hb (j+1))
  rw [hp,exp_finite_product]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j ∈ Finset.range N,(z j-Real.log (r j*r j))) =
      ∑ j ∈ Finset.range N, (-Real.log (lam j)+2*(q j-q (j+1))+err j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hloc j (Finset.mem_range.mp hj)
  dsimp only [d]
  rw [Finset.sum_add_distrib,hsum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,← Finset.mul_sum, sum_adjacent q N,
    sum_adjacent_rev (fun j => Real.log (b j)) N]
  linarith

/-- Actual tested quaternionic reset block I+Y. Its squared norm
    is |1+a|²+|b|², and the logarithmic correction has an explicit
    one-sided quadratic budget. Normalized Weyl trace = Re a. -/
theorem actual_tested_reset_log_budget (a b : ℂ)
    (hsmall : Complex.normSq a+Complex.normSq b ≤ 1)
    (hlogcap : |2*a.re+Complex.normSq a+Complex.normSq b| ≤ 1/2) :
    -Real.log (Complex.normSq (1+a)+Complex.normSq b) ≤
      -2*a.re+20*(Complex.normSq a+Complex.normSq b) := by
  let d := Complex.normSq a+Complex.normSq b
  let u := 2*a.re+d
  have hd : 0≤d := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hd1 : d≤1 := hsmall
  have hu : |u|≤1/2 := by simpa [u,d,add_assoc] using hlogcap
  have huL : -(1/2:ℝ)≤u := (abs_le.mp hu).1
  have hpos : 0<1+u := by linarith
  have hρ : Complex.normSq (1+a)+Complex.normSq b=1+u := by
    simp [u,d,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  rw [hρ]
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : (1+u)⁻¹-1 = -u+u^2/(1+u) := by
    field_simp [hpos.ne']
    ring
  have hfrac2 : u^2/(1+u) ≤ 2*u^2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1+2*u by linarith)]
  have hrea : a.re^2≤d := by
    unfold d
    rw [Complex.normSq_apply a,Complex.normSq_apply b]
    nlinarith [sq_nonneg a.im,sq_nonneg b.re,sq_nonneg b.im]
  have hdsq : d^2≤d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
  have husq : u^2≤10*d := by
    dsimp [u]
    nlinarith [sq_nonneg (2*a.re-d)]
  have hlog' : -Real.log (1+u) ≤ -u+2*u^2 := by linarith
  change -Real.log (1+u) ≤ -2*a.re+20*d
  dsimp [u] at hlog'
  nlinarith

#print axioms physical_weight_exp
#print axioms sum_adjacent
#print axioms sum_adjacent_rev
#print axioms exp_finite_product
#print axioms actual_tangent_weight_budget
#print axioms actual_tested_reset_log_budget
end OriginalActualVariableTangentScalar
