import XuGap.ActualStationaryJetReality948
import XuGap.ActualStationaryNativeRosterCtorRead948
import XuGap.ActualStationaryGraphReality948

/-! The projected reality hypothesis of the native Band receiver can
be recovered from the literal generated cochains instead of imposing
an independent projected matrix. The actual matching equations
register each generated degree with the same raw physical roster. -/
noncomputable section
namespace XuGap.ActualStationaryNativeRealityFromJets948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryGraphReality948
variable {n:ℕ} [NeZero n] {Λ:Type*} {C a ε U:ℝ}
local notation "Mat" => Matrix (FullIndex n) (FullIndex n) ℂ
local notation "J" => jMatrix n

theorem raw_real (rows:NativeRows n Λ C a ε U)
    (H Dd Q D G:Jet (R:=Mat))
    (hH:realJet J H) (hd:realJet J Dd) (hq:realJet J Q) (hD:realJet J D)
    (hG:realJet J G)
    (hRaw:rows.raw=(unmatched H Dd Q D G).c1+(unmatched H Dd Q D G).c2) :
    jReal J rows.raw := by
  have h:=real_unmatched J H Dd Q D G hH hd hq hD hG
  rw [hRaw]
  exact jReal_add J _ _ h.2.1 h.2.2

theorem projected_real (rows:NativeRows n Λ C a ε U) (P:Mat)
    (H Dd Q D G:Jet (R:=Mat)) (hP:jReal J P)
    (hH:realJet J H) (hd:realJet J Dd) (hq:realJet J Q) (hD:realJet J D)
    (hG:realJet J G)
    (hRaw:rows.raw=(unmatched H Dd Q D G).c1+(unmatched H Dd Q D G).c2) :
    jReal J (graphC P rows.raw) := by
  unfold graphC
  exact jReal_mul J _ _ (jReal_mul J _ _ (jReal_sub J _ _ (jReal_one J) hP)
    (raw_real rows H Dd Q D G hH hd hq hD hG hRaw)) hP

end XuGap.ActualStationaryNativeRealityFromJets948
end

#print axioms XuGap.ActualStationaryNativeRealityFromJets948.raw_real
#print axioms XuGap.ActualStationaryNativeRealityFromJets948.projected_real
