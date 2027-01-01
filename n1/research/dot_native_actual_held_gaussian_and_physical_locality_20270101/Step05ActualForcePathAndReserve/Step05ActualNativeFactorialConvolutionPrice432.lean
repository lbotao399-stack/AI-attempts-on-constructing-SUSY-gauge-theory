import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Exact factorial convolution price for genuine ordered Taylor
coefficients; the binomial identity grows as total occurrence
length to degree k, rather than exponentially in path length. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {A:Type}[NormedRing A]

theorem rawTopNativeFactorialConvolutionScalar432(x y:ℝ)(k:ℕ):
    ∑i∈Finset.range (k+1),(x^i/(i.factorial:ℝ))*(y^(k-i)/((k-i).factorial:ℝ))=
      (x+y)^k/(k.factorial:ℝ):=by
  rw [add_pow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hik:i≤k:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hb:(k.choose i:ℝ)*(i.factorial:ℝ)*((k-i).factorial:ℝ)=(k.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  field_simp [show (k.factorial:ℝ)≠0 by positivity,show (i.factorial:ℝ)≠0 by positivity,
    show ((k-i).factorial:ℝ)≠0 by positivity]
  linear_combination -(x^i*y^(k-i))*hb

theorem rawTopNativeFactorialConvolutionNorm432(f g:ℕ→A)(C D x y:ℝ)
    (hC:0≤C)(hD:0≤D)(hx:0≤x)(hy:0≤y)
    (hf:∀k,‖f k‖≤C*(x^k/(k.factorial:ℝ)))(hg:∀k,‖g k‖≤D*(y^k/(k.factorial:ℝ)))(k:ℕ):
    ‖∑i∈Finset.range (k+1),f i*g (k-i)‖≤C*D*((x+y)^k/(k.factorial:ℝ)):=by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _=>(norm_mul_le _ _).trans
    (mul_le_mul (hf i) (hg (k-i)) (norm_nonneg _) (by positivity)))).trans_eq ?_
  calc
    _=C*D*∑i∈Finset.range (k+1),(x^i/(i.factorial:ℝ))*(y^(k-i)/((k-i).factorial:ℝ)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    _=_:=by rw [rawTopNativeFactorialConvolutionScalar432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFactorialConvolutionScalar432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFactorialConvolutionNorm432
