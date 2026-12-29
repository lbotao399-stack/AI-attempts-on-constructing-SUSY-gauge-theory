import XuGap.OriginalShortBoxFourier851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {J:Type} [Fintype J] (L M m:J→ℕ) (p:Fin 4→ℝ)(N:ℝ) (hL:∀ j,0<L j)
/-- Literal primary Spin history(1) product over actual finer levels;
no reset of smoothing order. Restriction to one direction of p. -/
def originalShortHistoryA851 (t:ℝ):ℝ:=
  (∏ j,originalShortBox851 (L j) (fun i=>(M j:ℝ)*(t*p i/N))^(m j))^2
include hL in
theorem originalShortHistoryA_zero851:originalShortHistoryA851 L M m p N 0=1:=by
  unfold originalShortHistoryA851
  have he (j:J):(fun i:Fin 4=>(M j:ℝ)*((0:ℝ)*p i/N))=0:=by funext i;simp
  simp_rw [he,originalShortBox_zero851 _ (hL _),one_pow,Finset.prod_const_one]
  norm_num
/-- Actual finite product of original box profiles is differentiable;
older order history is not a new independent derivative supplier. -/
theorem originalShortHistoryA_diff851:DifferentiableAt ℝ (originalShortHistoryA851 L M m p N) 0:=by
  unfold originalShortHistoryA851 originalShortBox851 originalShortBoxAxis851
  fun_prop
#print axioms originalShortHistoryA_zero851
#print axioms originalShortHistoryA_diff851
end
end XuGap.NativeSchwartz
