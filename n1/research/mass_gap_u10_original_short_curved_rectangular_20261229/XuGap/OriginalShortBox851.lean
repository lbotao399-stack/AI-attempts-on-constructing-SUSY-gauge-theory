import XuGap.OriginalShortHistoryAlias851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
/-- Original centered probability box in its real Fourier form. For
odd ratio the offsets are integers and pair ±, so the cosine average
is the actual real part and equals its full Fourier sum on real q. -/
def originalShortBoxAxis851 (L:ℕ)(q:ℝ):ℝ:=
  (∑ j:Fin L,Real.cos ((((j.val:ℤ)-(((L-1)/2:ℕ):ℤ):ℤ):ℝ)*q))/(L:ℝ)
def originalShortBox851 (L:ℕ)(q:Fin 4→ℝ):ℝ:=∏ i,originalShortBoxAxis851 L (q i)
/-- The same actual centered box is periodic by the actual integer
alias displacement, not an assumed abstract interpolation. -/
theorem originalShortBoxAxis_period851 (L:ℕ)(q:ℝ)(r:ℤ):
    originalShortBoxAxis851 L (q+2*Real.pi*(r:ℝ))=originalShortBoxAxis851 L q:=by
  unfold originalShortBoxAxis851
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  let k:ℤ:=(j.val:ℤ)-(((L-1)/2:ℕ):ℤ)
  change Real.cos ((k:ℝ)*(q+2*Real.pi*(r:ℝ)))=Real.cos ((k:ℝ)*q)
  rw [show (k:ℝ)*(q+2*Real.pi*(r:ℝ))=(k:ℝ)*q+((k*r:ℤ):ℝ)*(2*Real.pi) by push_cast;ring]
  exact Real.cos_add_int_mul_two_pi _ _
theorem originalShortBox_period851 (L:ℕ)(q:Fin 4→ℝ)(r:Fin 4→ℤ):
    originalShortBox851 L (fun i=>q i+2*Real.pi*(r i:ℝ))=originalShortBox851 L q:=by
  unfold originalShortBox851
  apply Finset.prod_congr rfl
  intro i hi
  exact originalShortBoxAxis_period851 L (q i) (r i)
theorem originalShortBox_zero851 (L:ℕ)(hL:0<L):originalShortBox851 L 0=1:=by
  unfold originalShortBox851 originalShortBoxAxis851
  have hL':(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  simp [hL']
#print axioms originalShortBoxAxis_period851
#print axioms originalShortBox_period851
#print axioms originalShortBox_zero851
end
end XuGap.NativeSchwartz
