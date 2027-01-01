import B7ActualOldNativeFineReplica432
import B7ActualPortGuardIndexRank432
import XuGap.ActualU2GaugeMass

/-! Actual old ordinary raw fine parity replicas feed the true native
rank congruence and coarse matter collar, without importing old trace
or physical contact sources. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
set_option maxHeartbeats 1000000
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Index.Section Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open B7ActualOldNativeDoubledNode B7ActualOldAuthorPhysicalGroup
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
private theorem oldNativeFineRankLower432 (m B:Side):2≤(CSide m B).val:=by
  change 2≤m.val*2*B.val
  calc
    2=1*2*1:=by decide
    _≤m.val*2*B.val:=Nat.mul_le_mul (Nat.mul_le_mul m.pos (le_refl _)) B.pos

theorem oldNativeFineRankMod4AndGuard432 (m B:Side)(e:ℝ)(b:Ample B e)
    (U:Config (CSide m B).val)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val,∀i j:Fin 4,i≠j→
      ‖YM.CF.SU.fund (groupEquiv (groupFace U v i j))-1‖≤e ∧
      ‖(matter (groupEquiv (groupFace U v i j))).val-1‖≤e):
    PlaqBound matter (oldNativeGauge (CSide m B) (-1) U) (1/60) ∧
      PlaqBound matter (oldNativeGauge (CSide m B) (-1) (identityConfig (CSide m B).val)) (1/60) ∧
      (sea matter (oldNativeGauge (CSide m B) (-1) U) (-1)).rank ≡
        (sea matter (oldNativeGauge (CSide m B) (-1) (identityConfig (CSide m B).val)) (-1)).rank [MOD 4]:=by
  let N:=CSide m B
  letI : N.val.AtLeastTwo:=⟨oldNativeFineRankLower432 m B⟩
  let V:=oldFineNativeGauge N (parityReplica U)
  let F:=identityConfig N.val
  let V₀:=oldFineNativeGauge N (parityReplica F)
  let W:=oldNativeGauge N (-1) U
  let W₀:=oldNativeGauge N (-1) F
  let d:YM.Lattice.Site N:= -1
  have hV:Guard V e:=oldFineReplica_guard N U e b.1 h
  have hV₀:Guard V₀ e:=by
    apply oldFineReplica_guard N F e b.1
    intro v i j hij
    have hface:groupFace F v i j=1:=by simp [groupFace,F,identityConfig]
    rw [hface,map_one,YM.CF.SU.fund_one,map_one]
    constructor <;> simpa using b.1
  have hW:links V=W:=oldFineReplica_links N U
  have hW₀:links V₀=W₀:=oldFineReplica_links N F
  have hh:=Paper.actualPortGuardIndexRank432 b V V₀ hV hV₀ d
  rw [hW,hW₀] at hh
  exact hh

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeFineRankMod4AndGuard432
