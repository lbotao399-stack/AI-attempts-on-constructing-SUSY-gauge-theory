import XuGap.ActualStationaryScaleHistory948
import XuGap.ActualStationaryHistoryNativeBand948

/-! Only once, at the literal original NativeRows receiver, convert
site-block budgets to the 12 spin/color slot row budget. The same
history, valid condition, depth, radius and raw row are preserved. -/
noncomputable section
namespace XuGap.ActualStationaryScaledNativeHistory948
open XuGap.ActualStationaryScaleHistory948 XuGap.ActualStationaryHistoryProvider948
open XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.MagneticGrid Matrix
variable {Hist Λ:Type*} {n:ℕ} [NeZero n] {D:ℝ} {U:Config n}

def flatHistory (r:OriginalHistory Hist):OriginalHistory Hist :=
  scaleHistory r 12 (by norm_num)

def flatRows (r:OriginalHistory Hist) (z:Hist) (C:ℝ)
    (rows:NativeRows n Λ (12*r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1) :
    NativeRows n Λ ((flatHistory r).terminalCost z) (flatHistory r).a (C*(n:ℝ)⁻¹^2) 1 :=
  raiseCeiling rows (by unfold flatHistory; rw [terminal_scaled])

theorem flat_rows_same (r:OriginalHistory Hist) (z:Hist) (C:ℝ)
    (rows:NativeRows n Λ (12*r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1) :
    (flatRows r z C rows).raw=rows.raw := rfl

theorem flat_price (r:OriginalHistory Hist) (C:ℝ) :
    historyPrice (flatHistory r) C=12*historyPrice r C := by
  unfold flatHistory historyPrice
  rw [ceiling_scaled]
  change 12*r.ceiling*(C+4/(r.a/2)^2)=12*(r.ceiling*(C+4/(r.a/2)^2)); ring

def flatBand (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (12*r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice (flatHistory r) C) n)
    (hG:jReal (jMatrix n) (graphC (occupiedNative k (seam U)) rows.raw)) :
    Band U (totalPrice D (historyPrice (flatHistory r) C)) :=
  actual_history_band (flatHistory r) z hv C hC hsmall (flatRows r z C rows) k p h t hG

theorem flat_band_fields (r:OriginalHistory Hist) (z:Hist) (hv:r.valid z)
    (C:ℝ) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (rows:NativeRows n Λ (12*r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (historyPrice (flatHistory r) C) n)
    (hG:jReal (jMatrix n) (graphC (occupiedNative k (seam U)) rows.raw)) :
    let b:=flatBand r z hv C hC hsmall rows k p h t hG
    b.H=sampledH k (seam U) ∧ b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) rows.raw) ∧ b.width=k :=
  actual_history_band_fields (flatHistory r) z hv C hC hsmall (flatRows r z C rows) k p h t hG

end XuGap.ActualStationaryScaledNativeHistory948
end

#print axioms XuGap.ActualStationaryScaledNativeHistory948.flat_rows_same
#print axioms XuGap.ActualStationaryScaledNativeHistory948.flat_price
#print axioms XuGap.ActualStationaryScaledNativeHistory948.flat_band_fields
