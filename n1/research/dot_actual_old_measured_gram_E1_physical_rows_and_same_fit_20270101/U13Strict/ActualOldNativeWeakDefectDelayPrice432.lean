import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fixed-current-L protected delay arithmetic of the actual
separated defect. Never drop the genuine δ L cost; the old
schedule chooses L before the shrinking-field delay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
theorem actualOldNativeWeakDefectDelayPrice432
    (A B L H r t δ τ D:ℝ)
    (hA:0≤A)(hB:0≤B)(hL:0≤L)(hH:0≤H)(hr:0≤r)(ht:0≤t)(hτ:0≤τ)
    (hδ:δ≤H*r*t)(hD:D≤A*δ*L+B*τ):
    D≤(A*H*L+B)*(r*t+τ):=by
  calc
    _≤A*δ*L+B*τ:=hD
    _≤A*(H*r*t)*L+B*τ:=add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hA) hL) le_rfl
    _=(A*H*L)*(r*t)+B*τ:=by ring
    _≤(A*H*L+B)*(r*t+τ):=by
      nlinarith only [mul_nonneg (show 0≤A*H*L by positivity) hτ,
        mul_nonneg hB (show 0≤r*t by positivity)]

theorem actualOldNativeWeakDefectAnnularReserve432
    (A B L H r t δ τ D V0 C c:ℝ)
    (hA:0≤A)(hB:0≤B)(hL:0≤L)(hH:0≤H)(hr:0≤r)(ht:0≤t)(hτ:0≤τ)
    (hC:0≤C)(hδ:δ≤H*r*t)(hD:D≤A*δ*L+B*τ)
    (hOldDelay:3*V0^2*(A*H*L+B)*C*r^4*(r*t+τ)≤c/16):
    3*V0^2*D*C*r^4≤c/16:=by
  have h:=actualOldNativeWeakDefectDelayPrice432 A B L H r t δ τ D hA hB hL hH hr ht hτ hδ hD
  calc
    _=(3*V0^2*C*r^4)*D:=by ring
    _≤(3*V0^2*C*r^4)*((A*H*L+B)*(r*t+τ)):=mul_le_mul_of_nonneg_left h (by positivity)
    _=3*V0^2*(A*H*L+B)*C*r^4*(r*t+τ):=by ring
    _≤_:=hOldDelay
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakDefectDelayPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakDefectAnnularReserve432
