import XuGap.ActualStationaryHistoryNativeBand948
import XuGap.ActualStationaryTwoPhaseReality948

/-! Correct actual two-stage matching: first coefficient and
second AFTER the original degree-one transport. For a link Taylor
chart transport2 is retained in the total raw read; for a literal
curvature chart with no second-order transport it is zero. -/
noncomputable section
namespace XuGap.ActualStationaryTwoPhaseNativeBand948
open scoped Matrix BigOperators
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryTwoPhaseReality948
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.MagneticGrid
variable {Hist Λ:Type*} {n:ℕ} [NeZero n] {D:ℝ} {U:Config n}
local notation "Mat" => Matrix (FullIndex n) (FullIndex n) ℂ
local notation "J" => jMatrix n

theorem real_raw_two_phase {A a ε B:ℝ} (rows:NativeRows n Λ A a ε B)
    (H Dd Q F:Jet (R:=Mat)) (transport2:Mat)
    (ht:jReal J transport2) (hH:realJet J H) (hd:realJet J Dd)
    (hq:realJet J Q) (hF:realJet J F)
    (hRaw:rows.raw=first H Dd Q F+transport2+second H Dd Q F transport2) :
    jReal J rows.raw := by
  obtain ⟨h1,h2⟩:=real_two_phase J H Dd Q F transport2 ht hH hd hq hF
  rw [hRaw]
  exact jReal_add J _ _ (jReal_add J _ _ h1 ht) h2

def two_phase_history_band (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n)
    (H Dd Q F:Jet (R:=Mat)) (transport2:Mat)
    (ht:jReal J transport2) (hH:realJet J H) (hd:realJet J Dd)
    (hq:realJet J Q) (hF:realJet J F)
    (hRaw:rows.raw=first H Dd Q F+transport2+second H Dd Q F transport2) :
    Band U (totalPrice D (historyPrice r C)) :=
  actual_history_band r z hv C hC hsmall rows k p h t
    (by
      have hp:=actual_occupied_real r C k p h t
      unfold graphC
      exact jReal_mul J _ _ (jReal_mul J _ _ (jReal_sub J _ _ (jReal_one J) hp)
        (real_raw_two_phase rows H Dd Q F transport2 ht hH hd hq hF hRaw)) hp)

theorem two_phase_history_fields (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n)
    (H Dd Q F:Jet (R:=Mat)) (transport2:Mat)
    (ht:jReal J transport2) (hH:realJet J H) (hd:realJet J Dd)
    (hq:realJet J Q) (hF:realJet J F)
    (hRaw:rows.raw=first H Dd Q F+transport2+second H Dd Q F transport2) :
    let b:=two_phase_history_band r z hv C hC hsmall rows k p h t H Dd Q F transport2 ht hH hd hq hF hRaw
    b.H=sampledH k (seam U) ∧
    b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) rows.raw) ∧ b.width=k :=
  actual_history_band_fields r z hv C hC hsmall rows k p h t _

end XuGap.ActualStationaryTwoPhaseNativeBand948
end

#print axioms XuGap.ActualStationaryTwoPhaseNativeBand948.real_raw_two_phase
#print axioms XuGap.ActualStationaryTwoPhaseNativeBand948.two_phase_history_fields
