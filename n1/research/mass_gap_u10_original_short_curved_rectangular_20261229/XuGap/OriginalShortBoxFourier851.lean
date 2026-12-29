import XuGap.OriginalShortBox851
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
/-- Integer centered offset for the actual odd power-of-three box. -/
def originalShortBoxOffset851 (L:ℕ)(j:Fin L):ℤ:=(j.val:ℤ)-(((L-1)/2:ℕ):ℤ)
theorem originalShortOffset_rev851 (k:ℕ)(j:Fin (2*k+1)):
    originalShortBoxOffset851 (2*k+1) j.rev= -originalShortBoxOffset851 (2*k+1) j:=by
  unfold originalShortBoxOffset851
  rw [Fin.val_rev]
  have h:=j.isLt
  omega
/-- The literal centered Fourier probability average on the real axis
is the same cosine box used in the alias grouping. Sine terms cancel
by the actual finite reversal, not by dropping an imaginary component. -/
theorem originalShortBoxFourier851 (k:ℕ)(q:ℝ):
    ((originalShortBoxAxis851 (2*k+1) q:ℝ):ℂ)=
      (∑ j:Fin (2*k+1),Complex.exp ((((originalShortBoxOffset851 (2*k+1) j:ℤ):ℝ)*q:ℝ)*Complex.I))/((2*k+1:ℕ):ℂ):=by
  have hs:(∑ j:Fin (2*k+1),Real.sin ((originalShortBoxOffset851 (2*k+1) j:ℝ)*q))=0:=by
    let f:Fin (2*k+1)→ℝ:=fun j=>Real.sin ((originalShortBoxOffset851 (2*k+1) j:ℝ)*q)
    have he:∑ j,f (Fin.revPerm j)=∑ j,f j:=Equiv.sum_comp Fin.revPerm f
    have hn:∀ j,f (Fin.revPerm j)= -f j:=by
      intro j
      unfold f
      rw [Fin.revPerm_apply,originalShortOffset_rev851,Int.cast_neg,neg_mul,Real.sin_neg]
    simp_rw [hn,Finset.sum_neg_distrib] at he
    change ∑ j,f j=0
    linarith
  have he (j:Fin (2*k+1)):Complex.exp ((((originalShortBoxOffset851 (2*k+1) j:ℤ):ℝ)*q:ℝ)*Complex.I)=
      (Real.cos ((originalShortBoxOffset851 (2*k+1) j:ℝ)*q):ℂ)+(Real.sin ((originalShortBoxOffset851 (2*k+1) j:ℝ)*q):ℂ)*Complex.I:=by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp_rw [he,Finset.sum_add_distrib,←Finset.sum_mul,←Complex.ofReal_sum,hs]
  simp [originalShortBoxAxis851,originalShortBoxOffset851,Complex.ofReal_div]
#print axioms originalShortOffset_rev851
#print axioms originalShortBoxFourier851
end
end XuGap.NativeSchwartz
