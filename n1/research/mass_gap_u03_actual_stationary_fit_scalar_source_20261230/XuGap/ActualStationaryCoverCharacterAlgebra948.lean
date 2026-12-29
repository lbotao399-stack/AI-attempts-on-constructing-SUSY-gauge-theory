import XuGap.ActualStationaryCoverGenericCharacter948
import XuGap.ActualStationaryDeckCharacterPath948

/-! Exact original winding character, not a separately chosen
scalar straight path. The generic actual-cover product lemma
binds this to the literal native shift and winding. -/
noncomputable section
namespace XuGap.ActualStationaryCoverCharacterAlgebra948
open scoped BigOperators
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualStationaryDeckCharacter948
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericCharacter948
variable {n:ℕ} [NeZero n]

def actChar (q:Fin 4 → ℂ) (F:Site n → Index → COp) (x:Site n) (r:Index):COp:=
  actPhase (phase q) F x r

theorem actual_char_period_product (q:Fin 4 → ℂ) (hq:∀i,‖q i‖=1)
    (F G:Site n → Index → COp)
    (hF:∀x,Summable (fun r:Index=>‖F x r‖))
    (hG:∀x,Summable (fun r:Index=>‖G x r‖)) (x y:Site n):
    (∑ v:Site n,period (torusShift n) (actChar q F) x v*
      period (torusShift n) (actChar q G) v y)=
      period (torusShift n) (actChar q (prodCover (torusShift n) F G)) x y:=by
  have h0:∀i,q i ≠ 0:=fun i=>norm_ne_zero_iff.mp (by rw [hq];norm_num)
  exact phase_period_product (torusShift n) (fun x r s=>torusShift_add n x r s)
    (phase q) (phase_add q h0) (phase_norm q hq) F G hF hG x y

end XuGap.ActualStationaryCoverCharacterAlgebra948
end
#print axioms XuGap.ActualStationaryCoverCharacterAlgebra948.actual_char_period_product
