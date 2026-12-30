import OriginalActualFreeDFTKernel948
import OriginalActualNativePathSeam948
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeHalfPhase948
open ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ} [NeZero n]

def delta (n:ℕ) : ℂ := -Complex.I * (Real.pi:ℂ) / (n:ℂ)
def half1 (a:Fin n) : ℂ := Complex.exp (delta n * (a.val:ℂ))
def seam1 (a:Fin n) : ℂ := if a.val+1=n then -1 else 1

theorem delta_period : delta n*(n:ℂ) = -((Real.pi:ℂ)*Complex.I) := by
  unfold delta
  have hn:(n:ℂ)≠0:=by exact_mod_cast (NeZero.ne n)
  rw [div_mul_cancel₀ _ hn]
  ring

theorem half1_advance (a:Fin n) (hn:1<n) :
    half1 (a+1)=seam1 a * Complex.exp (delta n) * half1 a := by
  have hval : (a+1).val=(a.val+1)%n := by
    rw [Fin.val_add]
    simp [Fin.val_one, Nat.mod_eq_of_lt hn]
  unfold half1 seam1
  split_ifs with h
  · rw [hval,h,Nat.mod_self,Nat.cast_zero,mul_zero,Complex.exp_zero]
    rw [show (-1:ℂ)*Complex.exp (delta n)*Complex.exp (delta n*(a.val:ℂ)) =
      -Complex.exp (delta n + delta n*(a.val:ℂ)) by rw [Complex.exp_add]; ring]
    rw [show delta n + delta n*(a.val:ℂ)=delta n*(n:ℂ) by
      have hh : (a.val:ℂ)+1=(n:ℂ) := by exact_mod_cast h
      rw [←hh]; ring,delta_period,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  · have hlt : a.val+1<n := by omega
    rw [hval,Nat.mod_eq_of_lt hlt, Nat.cast_add,Nat.cast_one, mul_add,
      Complex.exp_add,one_mul,mul_comm,mul_one]

/-- Native actual all-AP seam is exactly the canonical half-character
increment, including at the wrap, not an arbitrary scalar twist. -/
theorem nativeHalf_advance (x:Site n) (μ:Fin 4) (hn:1<n) :
    half1 (coord (advance x μ) μ)=spinSeam x μ*Complex.exp (delta n)*half1 (coord x μ) := by
  have he:coord (advance x μ) μ=coord x μ+1 := by
    fin_cases μ <;> simp [coord,advance]
  rw [he,half1_advance _ hn]
  rfl

end
end XuGap.OriginalActualNativeHalfPhase948
#print axioms XuGap.OriginalActualNativeHalfPhase948.delta_period
#print axioms XuGap.OriginalActualNativeHalfPhase948.half1_advance
#print axioms XuGap.OriginalActualNativeHalfPhase948.nativeHalf_advance
