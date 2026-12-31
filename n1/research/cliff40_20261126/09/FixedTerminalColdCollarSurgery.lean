import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace FixedTerminalColdCollarSurgery
open scoped BigOperators

theorem cold_witness (a l P N : ℝ) (h : 1/4 < 2*(a*P+l*N)) :
    1/16 < a*P ∨ 1/16 < l*N := by
  by_contra! hn
  linarith

theorem lower_energy (k D a E n : ℝ) (hD : 0<D) (ha : 0≤a)
    (hk : k≤D*n) (hE : a*n≤E) :
    (a/D)*k≤E := by
  have h : k/D≤n := (div_le_iff₀ hD).2 (by simpa [mul_comm] using hk)
  have hh := mul_le_mul_of_nonneg_left h ha
  have he : a*(k/D)=(a/D)*k := by ring
  rw [he] at hh
  exact hh.trans hE

theorem late_margin (β a C k : ℝ) (hk : 0≤k)
    (h : 4*C≤β*a) :
    -β*a*k/2+C*k≤ -β*a*k/4 := by
  nlinarith [mul_le_mul_of_nonneg_right h hk]

theorem ratio_budget (N D b a : ℝ) (hb : 0<b) (hD : b≤D) (hN : N≤a) (ha : 0≤a) :
    N/D≤a/b := by
  have hd : 0<D := lt_of_lt_of_le hb hD
  apply (div_le_div_iff₀ hd hb).2
  calc
    N*b ≤ a*b := mul_le_mul_of_nonneg_right hN hb.le
    _ ≤ a*D := mul_le_mul_of_nonneg_left hD ha

theorem sum_free_tags {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι→ℝ) (b : ι→κ→ℝ)
    (ha : ∑ i, a i = 1) (hb : ∀ i, ∑ j, b i j = 1) :
    (∑ i, ∑ j, a i*b i j)=1 := by
  simp_rw [←Finset.mul_sum,hb,mul_one]
  exact ha

theorem exponential_budget (β a C k : ℝ) (hk : 0≤k)
    (h : 4*C≤β*a) :
    Real.exp (-β*a*k/2+C*k)≤Real.exp (-β*a*k/4) :=
  Real.exp_le_exp.mpr (late_margin β a C k hk h)
#print axioms cold_witness
#print axioms lower_energy
#print axioms late_margin
#print axioms ratio_budget
#print axioms sum_free_tags
#print axioms exponential_budget
end FixedTerminalColdCollarSurgery
