import Mathlib.Tactic
/-! The true original finite fine cut floor(r/100000) and
short comparison scale floor(R/L), before/fixed-L distinct. The
complete stored weak-ball radius ≤0.4 macro r with spare
for the rectangle and fixed predictor boxes after L,J. -/
namespace Step17Source.Occupied.Marked
theorem actualOldNativeScheduledWeakRadiusChoice432(R L:ℕ)(hL:0<L):
    L*(R/L)≤R ∧ (R/L)≤R/L ∧ R/L+(R/L)+2≤2*(R/L)+2:=by
  refine ⟨Nat.mul_div_le R L,le_rfl,?_⟩
  omega

theorem actualOldNativeMacroWeakBallFits432(r L b:ℕ)(hL:0<L)(hr:100*(b+4)≤r):
    5*(2*((r/100000)/L)+4+b)≤2*r:=by
  have h1:(r/100000)/L≤r/100000:=Nat.div_le_self _ _
  have h2:100000*(r/100000)≤r:=Nat.mul_div_le _ _
  omega

theorem actualOldNativeMacroCombinedWeakBallFits432(r L K b:ℕ)
    (hr:100*(4*(K/L)+12+b)≤r):
    5*(3*((r/100000)/L)+4*(K/L)+12+b)≤2*r:=by
  have h1:(r/100000)/L≤r/100000:=Nat.div_le_self _ _
  have h2:100000*(r/100000)≤r:=Nat.mul_div_le _ _
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledWeakRadiusChoice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMacroWeakBallFits432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMacroCombinedWeakBallFits432
