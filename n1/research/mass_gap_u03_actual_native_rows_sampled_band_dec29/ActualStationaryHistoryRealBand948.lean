import XuGap.ActualStationaryHistoryNativeBand948
import XuGap.ActualStationaryNativeRealityFromJets948

/-! Same actual generated rows and native occupied plane, with
projected graph reality now derived from exact real coefficient
jet algebra instead of a separate graph-reality input. -/
noncomputable section
namespace XuGap.ActualStationaryHistoryRealBand948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryNativeRealityFromJets948
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.MagneticGrid
variable {Hist Λ:Type*} {n:ℕ} [NeZero n] {D:ℝ} {U:Config n}
local notation "Mat" => Matrix (FullIndex n) (FullIndex n) ℂ
local notation "J" => jMatrix n

def generated_history_band (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n)
    (H Dd Q F G:Jet (R:=Mat))
    (hH:realJet J H) (hd:realJet J Dd) (hq:realJet J Q)
    (hF:realJet J F) (hG:realJet J G)
    (hRaw:rows.raw=(unmatched H Dd Q F G).c1+(unmatched H Dd Q F G).c2) :
    Band U (totalPrice D (historyPrice r C)) :=
  actual_history_band r z hv C hC hsmall rows k p h t
    (projected_real rows (occupiedNative k (seam U)) H Dd Q F G
      (actual_occupied_real r C k p h t) hH hd hq hF hG hRaw)

theorem generated_history_fields (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n)
    (H Dd Q F G:Jet (R:=Mat))
    (hH:realJet J H) (hd:realJet J Dd) (hq:realJet J Q)
    (hF:realJet J F) (hG:realJet J G)
    (hRaw:rows.raw=(unmatched H Dd Q F G).c1+(unmatched H Dd Q F G).c2) :
    let b:=generated_history_band r z hv C hC hsmall rows k p h t H Dd Q F G hH hd hq hF hG hRaw
    b.H=sampledH k (seam U) ∧
    b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) rows.raw) ∧ b.width=k :=
  actual_history_band_fields r z hv C hC hsmall rows k p h t _

end XuGap.ActualStationaryHistoryRealBand948
end

#print axioms XuGap.ActualStationaryHistoryRealBand948.generated_history_fields
