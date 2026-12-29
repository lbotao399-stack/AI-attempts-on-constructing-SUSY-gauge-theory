import XuGap.ActualStationaryCompleteTerminalPacket948
import XuGap.ActualStationaryScaledNativeHistory948
import XuGap.ActualStationaryTwoPhaseNativeBand948

/-! Actual complete registered terminal COp history → original
native SampledBand. Canonical same history budgets, true terminal
rows, once-only flatten and actual two-phase reality all composed.
Physical source equalities, not independent matrices, are explicit. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteNativeBand948
open scoped Matrix BigOperators
open XuGap.ActualStationaryCompleteHistoryCtor948
open XuGap.ActualStationaryCompleteTerminalPacket948
open XuGap.ActualStationaryScaledNativeHistory948 XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualStationaryTwoPhaseNativeBand948 XuGap.ActualStationaryTwoPhaseReality948
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryJetReality948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.MagneticGrid
variable {n:ℕ} [NeZero n] {M L R Hist:Type*} {D:ℝ} {U:Config n}
local notation "Mat" => Matrix (FullIndex n) (FullIndex n) ℂ
local notation "J" => jMatrix n

structure NativeInput (P:ActualHistory Hist) (h:Hist) (C:ℝ) where
  Z : Terminal (n:=n) (M:=M) (L:=L) (R:=R) P h (C*(n:ℝ)⁻¹^2) 1
  hv : P.valid h
  hC : 0≤C
  hsmall : C*(n:ℝ)⁻¹^2≤1
  H : Jet (R:=Mat)
  Dd : Jet (R:=Mat)
  Q : Jet (R:=Mat)
  F : Jet (R:=Mat)
  transport2 : Mat
  ht : jReal J transport2
  hH : realJet J H
  hd : realJet J Dd
  hq : realJet J Q
  hF : realJet J F
  reg1 : Z.A.read Z.u=first H Dd Q F+transport2
  reg2 : Z.B.read Z.u=second H Dd Q F transport2

variable {P:ActualHistory Hist} {h:Hist} {C:ℝ}
def NativeInput.rows (S:NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C):
    XuGap.ActualStationaryCountableNative948.NativeRows n (L⊕R)
      ((flatHistory P.original).terminalCost h) (flatHistory P.original).a (C*(n:ℝ)⁻¹^2) 1 :=
  flatRows P.original h C S.Z.rows

theorem NativeInput.real_read (S:NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C):
    S.rows.raw=first S.H S.Dd S.Q S.F+S.transport2+second S.H S.Dd S.Q S.F S.transport2 := by
  unfold NativeInput.rows
  rw [flat_rows_same,S.Z.actual_read,S.reg1,S.reg2]

def NativeInput.band (S:NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C)
    (k:ℕ) (p:0≤D) (loop:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice (flatHistory P.original) C) n) :
    Band U (totalPrice D (historyPrice (flatHistory P.original) C)) :=
  two_phase_history_band (flatHistory P.original) h S.hv C S.hC S.hsmall S.rows
    k p loop t S.H S.Dd S.Q S.F S.transport2 S.ht S.hH S.hd S.hq S.hF S.real_read

theorem NativeInput.fields (S:NativeInput (n:=n) (M:=M) (L:=L) (R:=R) P h C)
    (k:ℕ) (p:0≤D) (loop:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice (flatHistory P.original) C) n) :
    let b:=S.band k p loop t
    b.H=sampledH k (seam U) ∧
    b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) (S.Z.A.read S.Z.u+S.Z.B.read S.Z.u)) ∧
    b.width=k := by
  have h:=two_phase_history_fields (flatHistory P.original) h S.hv C S.hC S.hsmall S.rows
    k p loop t S.H S.Dd S.Q S.F S.transport2 S.ht S.hH S.hd S.hq S.hF S.real_read
  change (S.band k p loop t).H=sampledH k (seam U) ∧
    (S.band k p loop t).C₀=pullMatrix (graphC (occupiedNative k (seam U)) (S.Z.A.read S.Z.u+S.Z.B.read S.Z.u)) ∧
    (S.band k p loop t).width=k
  change (S.band k p loop t).H=sampledH k (seam U) ∧
    (S.band k p loop t).C₀=pullMatrix (graphC (occupiedNative k (seam U)) S.rows.raw) ∧
    (S.band k p loop t).width=k at h
  unfold NativeInput.rows at h
  rwa [flat_rows_same,S.Z.actual_read] at h

end XuGap.ActualStationaryCompleteNativeBand948
end

#print axioms XuGap.ActualStationaryCompleteNativeBand948.NativeInput.real_read
#print axioms XuGap.ActualStationaryCompleteNativeBand948.NativeInput.fields
