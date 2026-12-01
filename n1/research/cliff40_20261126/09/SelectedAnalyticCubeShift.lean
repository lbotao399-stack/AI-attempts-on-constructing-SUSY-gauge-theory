import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace SelectedAnalyticCubeShift
open scoped BigOperators
section Ring
variable {R : Type*} [Ring R]
/-- Source-normalized Gaussian residual exponent, at side translation only. -/
theorem gaussian_side (x k u : R) (h : x*k*u=u*k*x) :
    (x-u)*k*(x-u)=x*k*x-2*(u*k*x)+u*k*u := by
  calc
    _ = x*k*x-x*k*u-u*k*x+u*k*u := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring
end Ring
/-- Gaussian offset maximization without a bound on held conditional mean. -/
theorem offset_square (u s a M : ℝ) (hM : 0<M) :
    -u^2/(2*M)+s*a*u ≤ M*a^2*s^2/2 := by
  have h := sq_nonneg (u-M*a*s)
  apply (mul_le_mul_iff_right₀ (show 0<2*M by positivity)).1
  field_simp
  nlinarith
/-- One same event: min(U² p, U V) ≤ geometric mixed upper, without introducing L4. -/
theorem shared_event_square (l U V p : ℝ)
    (hl : 0≤l) (_hU : 0≤U) (_hV : 0≤V) (hp : 0≤p)
    (h1 : l≤U^2*p) (h2 : l≤U*V) :
    l^2 ≤ U^3*V*p := by
  have h := mul_le_mul h1 h2 hl (by positivity : 0≤U^2*p)
  nlinarith
/-- The fixed side Cauchy margin explicitly survives the event interpolation. -/
theorem side_margin (c R : ℝ) (hc : 0≤c) :
    (3/4:ℝ)*(c*R^2/16)+(1/4:ℝ)*(-3*c*R^2/4) ≤ -c*R^2/8 := by
  have h : 0≤c*R^2 := by positivity
  nlinarith
/-- Per-coordinate side ticket and one marked δ slot geometric factor. -/
theorem side_factor (d s : ℝ) (hs : 0<s) (hds : d<s) :
    d/(1-d/s) = d*s/(s-d) := by
  have hz : s-d≠0 := ne_of_gt (sub_pos.mpr hds)
  have hh : (1-d/s)≠0 := ne_of_gt (sub_pos.mpr ((div_lt_iff₀ hs).2 (by simpa using hds)))
  field_simp
/-- Product-cut side count remains per coordinate, also for overlapping reads. -/
theorem side_product (x : ℝ) (hx : 0≤x) (n : ℕ) :
    (1+x)^n ≤ Real.exp ((n:ℝ)*x) := by
  have h : 1+x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  calc
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by linarith) h n
    _ = _ := by rw [← Real.exp_nat_mul]
/-- Rooted analytic and side marks sum against one common row root. -/
theorem root_sum {ι : Type*} [Fintype ι] (b g : ι→ℝ) (B Γ : ℝ)
    (hb : ∀i,0≤b i) (hB : (∑i,b i)≤B) (hΓ : 0≤Γ)
    (hg : ∀i,g i≤Γ) :
    (∑i,b i*g i) ≤ B*Γ := by
  calc
    _ ≤ ∑i,b i*Γ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hb i)
    _ = (∑i,b i)*Γ := by rw [← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hB hΓ
#print axioms gaussian_side
#print axioms offset_square
#print axioms shared_event_square
#print axioms side_margin
#print axioms side_factor
#print axioms side_product
#print axioms root_sum
end SelectedAnalyticCubeShift
