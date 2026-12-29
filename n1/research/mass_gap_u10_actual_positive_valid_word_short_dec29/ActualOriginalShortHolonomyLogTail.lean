import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap
noncomputable section
/-- Actual small-branch matrix log remainder, coefficients
(-1)^(n+3)/(n+2), all norm≤1/2. General normed algebra estimates
retain original ordered powers and require no commuting links. -/
theorem actualShortHolonomyLogTail {R:Type} [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
    [CompleteSpace R] (u:R) (hu:‖u‖<1) (c:Nat→ℂ) (hc:∀ n,‖c n‖≤1/2):
    ‖∑' n:Nat,c n • u^(n+2)‖≤‖u‖^2/(2*(1-‖u‖)):=by
  let s:=‖u‖
  have hs:0≤s:=norm_nonneg _
  have hsum:Summable (fun n:Nat=>s^2/2*s^n):=
    (summable_geometric_of_lt_one hs hu).mul_left _
  have hbound(n:Nat):‖c n • u^(n+2)‖≤s^2/2*s^n:=by
    rw [norm_smul]
    have hp:‖u^(n+2)‖≤s^(n+2):=norm_pow_le _ _
    calc
      _≤(1/2:ℝ)*s^(n+2):=mul_le_mul (hc n) hp (norm_nonneg _) (by norm_num)
      _=s^2/2*s^n:=by rw [pow_add];ring
  have hterm:Summable (fun n:Nat=>‖c n • u^(n+2)‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbound hsum
  calc
    ‖∑' n:Nat,c n • u^(n+2)‖≤∑' n:Nat,‖c n • u^(n+2)‖:=norm_tsum_le_tsum_norm hterm
    _≤∑' n:Nat,s^2/2*s^n:=hterm.tsum_le_tsum hbound hsum
    _=‖u‖^2/(2*(1-‖u‖)):=by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hs hu]
      dsimp [s]
      field_simp
#print axioms actualShortHolonomyLogTail
end
end XuGap
