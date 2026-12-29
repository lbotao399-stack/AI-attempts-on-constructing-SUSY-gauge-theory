import XuGap.ActualStationaryTwoPhaseNativeBand948

/-! Direct actual terminal source at the end of a variable-rate
history. Uses the true terminal rooted mass and its actual
stage bound, rather than constructing a synthetic fixed-rate
history. The original native SampledBand type is unchanged. -/
noncomputable section
namespace XuGap.ActualStationaryTerminalBoundBand948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeStationaryGraph
open XuGap.ActualStationaryGraphReality948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryCountableNative948 XuGap.ActualStationaryHistoryRead948
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryTwoPhaseNativeBand948
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryJetReality948
variable {n:ℕ} [NeZero n] {Λ:Type*} {D:ℝ} {U:Config n}
variable {A B a C:ℝ}
local notation "Mat" => Matrix (FullIndex n) (FullIndex n) ℂ
local notation "J" => jMatrix n

def terminalPrice (a B C:ℝ):ℝ:=B*(C+4/(a/2)^2)

def terminalStationary (rows:NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (hAB:A≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (H:Mat) (hH:jReal J H) (hG:jReal J (graphC H rows.raw)):
    Stationary (spinAverage rows.raw) (terminalPrice a B C) := by
  obtain ⟨real,hr,hc,_,_⟩:=read_at_cutoff (raiseCeiling rows hAB) ha hB hC hsmall H hH hG
  exact ⟨rootRate a,rootRate_nonneg ha,min_le_right _ _,by unfold terminalPrice; positivity,real,hr,hc⟩

def terminalBand (rows:NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (hAB:A≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (terminalPrice a B C) n)
    (hG:jReal J (graphC (occupiedNative k (seam U)) rows.raw)):
    Band U (totalPrice D (terminalPrice a B C)) := by
  have d:0≤D*(n:ℝ)⁻¹^2:=by positivity
  have hl:=loss_ready t
  have q:loss (D*(n:ℝ)⁻¹^2)<1:=by linarith
  exact sampledBand k p h t (terminalStationary rows hAB hB ha hC hsmall _ (occupied_real d h q k) hG)

theorem terminalBand_fields (rows:NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (hAB:A≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (terminalPrice a B C) n)
    (hG:jReal J (graphC (occupiedNative k (seam U)) rows.raw)):
    let b:=terminalBand rows hAB hB ha hC hsmall k p h t hG
    b.H=sampledH k (seam U) ∧
    b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) rows.raw) ∧ b.width=k:=by
  have d:0≤D*(n:ℝ)⁻¹^2:=by positivity
  have hl:=loss_ready t
  have q:loss (D*(n:ℝ)⁻¹^2)<1:=by linarith
  have hH:=occupied_real d h q k
  have eq:graphC (occupiedNative k (seam U)) (spinAverage rows.raw)=
    graphC (occupiedNative k (seam U)) rows.raw :=
    (read_at_cutoff (raiseCeiling rows hAB) ha hB hC hsmall _ hH hG).2.2.2.1
  have bb:=sampled_fields k p h t (terminalStationary rows hAB hB ha hC hsmall _ hH hG)
  unfold terminalBand
  exact ⟨bb.1,bb.2.1.trans (congrArg pullMatrix eq),bb.2.2⟩

end XuGap.ActualStationaryTerminalBoundBand948
end
#print axioms XuGap.ActualStationaryTerminalBoundBand948.terminalStationary
#print axioms XuGap.ActualStationaryTerminalBoundBand948.terminalBand_fields
