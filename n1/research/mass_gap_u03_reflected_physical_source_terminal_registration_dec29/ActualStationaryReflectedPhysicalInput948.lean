import XuGap.ActualStationaryReflectedNativeInput948
import XuGap.ActualStationaryReflectedPairReality948

/-! End-to-end native input from literal physical first/second
source and original anti-linear real jets. No separately assumed
native reality, native fitted raw read or spin convention. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedPhysicalInput948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedRoster948 XuGap.ActualStationaryReflectedJet948
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualStationaryReflectedNativeInput948
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryTwoPhaseReality948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryCompleteHistoryCtor948 XuGap.ActualStationaryCompleteTerminalPacket948
open XuGap.ActualStationaryCompleteNativeBand948
variable {n:ℕ} [NeZero n] {M L R Hist:Type*}
variable {P:ActualHistory Hist} {h:Hist} {C:ℝ}
local notation "J" => jMatrix n

theorem reflected_realJet (H:Jet (R:=Op n)) (h:realJet pairPhysical H):realJet J (pushJet H):=
  ⟨reflected_real H.c0 h.1,reflected_real H.c1 h.2.1,reflected_real H.c2 h.2.2⟩

def physicalInput (Z:Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h (C*(n:ℝ)⁻¹^2) 1)
    (hv:P.valid h) (hC:0≤C) (hs:C*(n:ℝ)⁻¹^2≤1)
    (A:Family (Slot n) M L 1) (B:Family (Slot n) M R 2)
    (ha:Z.A=pushFamily A) (hb:Z.B=pushFamily B)
    (H Dd Q F:Jet (R:=Op n)) (t:Op n)
    (ht:jReal pairPhysical t) (hH:realJet pairPhysical H) (hd:realJet pairPhysical Dd)
    (hq:realJet pairPhysical Q) (hF:realJet pairPhysical F)
    (hA:A.read Z.u=first H Dd Q F+t) (hB:B.read Z.u=second H Dd Q F t):
    NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C :=
  reflectedInput Z hv hC hs A B ha hb H Dd Q F t
    (reflected_real t ht) (reflected_realJet H hH) (reflected_realJet Dd hd)
    (reflected_realJet Q hq) (reflected_realJet F hF) hA hB

end XuGap.ActualStationaryReflectedPhysicalInput948
end
#print axioms XuGap.ActualStationaryReflectedPhysicalInput948.reflected_realJet
#print axioms XuGap.ActualStationaryReflectedPhysicalInput948.physicalInput
