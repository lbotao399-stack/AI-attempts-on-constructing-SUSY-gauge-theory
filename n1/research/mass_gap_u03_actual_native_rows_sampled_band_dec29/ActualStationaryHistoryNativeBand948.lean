import SampledBand
import XuGap.ActualStationaryHistoryProvider948

/-! Source integration into the original NativeGrid receiver. Requires
the exact pinned imported SampledBand olean; not a substitute definition. -/
noncomputable section
namespace XuGap.ActualStationaryHistoryNativeBand948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryGraphReality948 XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualMagneticGraphClosure
open XuGap.MagneticGrid (Stationary nativeReal)
variable {Hist Λ : Type*} {n : ℕ} [NeZero n]

def actual_history_stationary (r : OriginalHistory Hist) (h : Hist) (hv : r.valid h)
    (C : ℝ) (hC : 0 ≤ C) (hsmall : C*(n:ℝ)⁻¹^2 ≤ 1)
    (rows : NativeRows n Λ (r.terminalCost h) r.a (C*(n:ℝ)⁻¹^2) 1)
    (H : M n) (hH : jReal (jMatrix n) H) (hG : jReal (jMatrix n) (graphC H rows.raw)) :
    Stationary (spinAverage rows.raw) (r.ceiling*(C+4/(r.a/2)^2)) := by
  obtain ⟨real,hr,hc,_,_⟩ := r.native_read h hv n C hC hsmall rows H hH hG
  have hA : 0 ≤ r.ceiling := by unfold OriginalHistory.ceiling; linarith [r.hB1,r.hB2]
  exact ⟨rootRate r.a,rootRate_nonneg r.ha,min_le_right _ _,by positivity,real,hr,hc⟩


open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.MagneticGrid
variable {D C : ℝ} {U : Config n}

def historyPrice (r:OriginalHistory Hist) (C:ℝ) :ℝ :=
  r.ceiling*(C+4/(r.a/2)^2)

/-- Actual native occupied plane is quaternionic on the same
admissible reference and the same sign width, no independent H. -/
theorem actual_occupied_real (r:OriginalHistory Hist) (C:ℝ) (k:ℕ)
    (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n) :
    jReal (jMatrix n) (occupiedNative k (seam U)) := by
  have d:0≤D*(n:ℝ)⁻¹^2:=by positivity
  have l:=loss_ready t
  have q:loss (D*(n:ℝ)⁻¹^2)<1:=by linarith
  exact occupied_real d h q k

/-- Exact original sampledBand from the generated history. The sole
pointwise reality input is the physically projected raw graph itself. -/
def actual_history_band (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n)
    (hG:jReal (jMatrix n) (graphC (occupiedNative k (seam U)) rows.raw)) :
    Band U (totalPrice D (historyPrice r C)) :=
  sampledBand k p h t (actual_history_stationary r z hv C hC hsmall rows _
    (actual_occupied_real r C k p h t) hG)

theorem actual_history_band_fields (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice r C) n)
    (hG:jReal (jMatrix n) (graphC (occupiedNative k (seam U)) rows.raw)) :
    let b:=actual_history_band r z hv C hC hsmall rows k p h t hG
    b.H=sampledH k (seam U) ∧
    b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) rows.raw) ∧ b.width=k := by
  have hH:=actual_occupied_real r C k p h t
  have eq:graphC (occupiedNative k (seam U)) (spinAverage rows.raw)=
    graphC (occupiedNative k (seam U)) rows.raw :=
    (r.native_read z hv n C hC hsmall rows _ hH hG).2.2.2.1
  have b:=sampled_fields k p h t
    (actual_history_stationary r z hv C hC hsmall rows _ hH hG)
  change (actual_history_band r z hv C hC hsmall rows k p h t hG).H=sampledH k (seam U) ∧
     (actual_history_band r z hv C hC hsmall rows k p h t hG).C₀=
       pullMatrix (graphC (occupiedNative k (seam U)) rows.raw) ∧
     (actual_history_band r z hv C hC hsmall rows k p h t hG).width=k
  unfold actual_history_band
  exact ⟨b.1,b.2.1.trans (congrArg pullMatrix eq),b.2.2⟩

end XuGap.ActualStationaryHistoryNativeBand948
end

#print axioms XuGap.ActualStationaryHistoryNativeBand948.actual_history_stationary

#print axioms XuGap.ActualStationaryHistoryNativeBand948.actual_occupied_real
#print axioms XuGap.ActualStationaryHistoryNativeBand948.actual_history_band_fields
