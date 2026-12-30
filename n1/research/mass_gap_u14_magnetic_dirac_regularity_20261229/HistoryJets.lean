import Regularity.HistoryRoster
import XuGap.ActualStationaryTwoPhaseNativeBand948
import XuGap.ActualStationaryHistoryRealBand948

/-!
# Two routes to reality from the original coefficient reads, including the transported linear row
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualMagneticGraphClosure
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {Hist Λ : Type*} {n : ℕ} [NeZero n] {W C : ℝ} {A : Config n}
variable {r : OriginalHistory Hist} {p : PatchChoice} {j : ℕ}
local notation "Rows" => Matrix (FullIndex n) (FullIndex n) ℂ


open XuGap.ActualStationaryNativeRosterCtorRead948
open XuGap.ActualStationaryNativeRosterCtor948
open XuGap.ActualStationaryNativeRosterRead948
open XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
variable {M L R : Type*} {k : ℕ}
local notation "Index" => FullIndex n

open XuGap.ActualStationaryCountableRows948
variable {F : Family (FullIndex n) M L 1} {G : Family (FullIndex n) M R 2} {u : M → ℂ}
variable {d : FullIndex n → FullIndex n → L ⊕ R → ℕ} {w : FullIndex n → FullIndex n → L ⊕ R → Bool}
variable {a b ε : ℝ}

open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryTwoPhaseReality948 XuGap.ActualStationaryTwoPhaseNativeBand948
open XuGap.ActualStationaryNativeRealityFromJets948
local notation "J" => jMatrix n
local notation "Jets" => Jet (R:=Rows)

theorem transported_reality (ha : 0 < a) (he : 0 ≤ ε) (h : ε ≤ 1)
    (rows : NativeRows n (L ⊕ R) b a ε 1) (t : rows.t = nativeTerm F G u d w)
    (H D Q V : Jets) (T : Rows)
    (ht : jReal J T) (hH : realJet J H) (hd : realJet J D)
    (hq : realJet J Q) (hv : realJet J V)
    (f : F.read u = XuGap.ActualStationaryTwoPhaseReality948.first H D Q V + T) (g : G.read u = XuGap.ActualStationaryTwoPhaseReality948.second H D Q V T) :
    jReal J rows.raw := by
  apply real_raw_two_phase rows H D Q V T ht hH hd hq hv
  rw [roster_read ha he h rows t,f,g]

theorem literal_reality (ha : 0 < a) (he : 0 ≤ ε) (h : ε ≤ 1)
    (rows : NativeRows n (L ⊕ R) b a ε 1) (t : rows.t = nativeTerm F G u d w)
    (H D Q V T : Jets)
    (hH : realJet J H) (hd : realJet J D) (hq : realJet J Q)
    (hv : realJet J V) (ht : realJet J T)
    (f : F.read u = (unmatched H D Q V T).c1)
    (g : G.read u = (unmatched H D Q V T).c2) :
    jReal J rows.raw := by
  apply raw_real rows H D Q V T hH hd hq hv ht
  rw [roster_read ha he h rows t,f,g]

theorem matching_reality (H D Q V : Jets) (T : Rows)
    (ht : jReal J T) (hH : realJet J H) (hd : realJet J D)
    (hq : realJet J Q) (hv : realJet J V)
    (f : F.read u = XuGap.ActualStationaryTwoPhaseReality948.first H D Q V + T) (g : G.read u = XuGap.ActualStationaryTwoPhaseReality948.second H D Q V T) :
    jReal J (F.read u + G.read u) := by
  obtain ⟨s,q⟩ := real_two_phase J H D Q V T ht hH hd hq hv
  rw [f,g]
  exact jReal_add _ _ _ (jReal_add _ _ _ s ht) q

#print axioms XuGap.MagneticGrid.Regularity.transported_reality
#print axioms XuGap.MagneticGrid.Regularity.literal_reality
#print axioms XuGap.MagneticGrid.Regularity.matching_reality

end XuGap.MagneticGrid.Regularity
