import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace XuGap.NativeSchwartz
/-- Original Short (19)-(20): keep the literal same output rate κ,
pay every open end and farthest label simultaneously. The 3/4 input
reserve and 3/2 line reserve are not spent on changes of root. -/
theorem originalShortCoverBudget851
    (κ κ₀ L n S D c w:ℝ)
    (hκ:0≤κ)(hL:0<L)(hS:0≤S)
    (hScale:κ*n=κ₀/2)(hL4:4*n≤L)
    (hPath:w≤κ*n*(S/L+D)+c):
    w≤κ*S/4+κ₀*D/2+c:=by
  have hcoef:n/L≤1/4:=(div_le_iff₀ hL).2 (by linarith)
  have hterm:κ*S*(n/L)≤κ*S*(1/4):=
    mul_le_mul_of_nonneg_left hcoef (mul_nonneg hκ hS)
  calc
    w≤κ*n*(S/L+D)+c:=hPath
    _=κ*S*(n/L)+(κ*n)*D+c:=by ring
    _≤κ*S/4+κ₀*D/2+c:=by rw [hScale];linarith
/-- From the same line exponent 2κ₀ and the output payment κ₀/2,
the remaining line weight can split into one entire row reserve κ₀
and one marked-tail reserve κ₀/2. -/
theorem originalShortCoverReserve851
    (κ κ₀ S D c w:ℝ)(h:w≤κ*S/4+κ₀*D/2+c):
    w-κ*S-2*κ₀*D≤ -(3*κ*S/4)-κ₀*D-κ₀*D/2+c:=by linarith
#print axioms originalShortCoverBudget851
#print axioms originalShortCoverReserve851
end XuGap.NativeSchwartz
