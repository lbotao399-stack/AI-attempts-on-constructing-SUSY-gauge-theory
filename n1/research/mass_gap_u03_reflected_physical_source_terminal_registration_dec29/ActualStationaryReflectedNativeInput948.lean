import XuGap.ActualStationaryReflectedTwoPhase948
import XuGap.ActualStationaryCompleteNativeBand948

/-! The same complete terminal packet is registered to original
physical fit by literal reflected coefficient arrays and matrix jets.
No independent native first/second read equality is required. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedNativeInput948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedRoster948 XuGap.ActualStationaryReflectedJet948
open XuGap.ActualStationaryReflectedTwoPhase948
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryTwoPhaseReality948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryCompleteHistoryCtor948 XuGap.ActualStationaryCompleteTerminalPacket948
open XuGap.ActualStationaryCompleteNativeBand948
variable {n:ℕ} [NeZero n] {M L R Hist:Type*}
variable {P:ActualHistory Hist} {h:Hist} {C:ℝ}
local notation "J" => jMatrix n

def reflectedInput (Z:Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h (C*(n:ℝ)⁻¹^2) 1)
    (hv:P.valid h) (hC:0≤C) (hs:C*(n:ℝ)⁻¹^2≤1)
    (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2)
    (ha:Z.A=pushFamily A) (hb:Z.B=pushFamily B)
    (H Dd Q F:Jet (R:=Op n)) (t:Op n)
    (ht:jReal J (pushMatrix t)) (hH:realJet J (pushJet H)) (hd:realJet J (pushJet Dd))
    (hq:realJet J (pushJet Q)) (hF:realJet J (pushJet F))
    (hA:A.read Z.u=first H Dd Q F+t) (hB:B.read Z.u=second H Dd Q F t):
    NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C where
  Z:=Z
  hv:=hv
  hC:=hC
  hsmall:=hs
  H:=pushJet H
  Dd:=pushJet Dd
  Q:=pushJet Q
  F:=pushJet F
  transport2:=pushMatrix t
  ht:=ht
  hH:=hH
  hd:=hd
  hq:=hq
  hF:=hF
  reg1:=by rw [ha]; exact actual_reflected_reg1 A Z.u H Dd Q F t hA
  reg2:=by rw [hb]; exact actual_reflected_reg2 B Z.u H Dd Q F t hB

end XuGap.ActualStationaryReflectedNativeInput948
end
#print axioms XuGap.ActualStationaryReflectedNativeInput948.reflectedInput
