import B7ActualGroupMultistart432
import B7ActualCriticalMultistart432
import OriginalActualSelectedComplementCap432

namespace ActualU08RosterHeightCap432
open scoped BigOperators Matrix
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect OriginalActualPairedGram432
noncomputable section
variable {Ω:Type*}[MeasurableSpace Ω]{n:ℕ}[NeZero n]{k r:ℕ}{σ:Type*}[DecidableEq σ]

def retainedRead (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(q:PIndex r)(N:ℕ)(p:PIndex k):ℂ :=
  ∑ x:Slot n,S.basis ω x p * rows ω q N x

def actualRetainedHeightDensity (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(N:ℕ)(ω:Ω):ℝ :=
  gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re*
  heightL1 (S.tag ω) (S.weight ω) (fun p q=>retainedRead R m S rows ω q N p)

omit [DecidableEq σ] in
theorem actualPickedReadSignedDifference (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ):
  pickedSpectralMatrix R m S rows ω t =
    (fun p q=> signedDifference (retainedRead R m S rows ω) q (t q) p) := by
  ext p q
  unfold pickedSpectralMatrix
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, pickedRawMatrix]
  cases ht:t q with
  | zero => simp [signedDifference,retainedRead]
  | succ j => simp [signedDifference,retainedRead,mul_sub,Finset.sum_sub_distrib]

theorem actualRetainedHeightPointwise (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(N:ℕ)
    (hVac:0≤gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re):
    actualRetainedHeightDensity R β m S rows N ω ≤
      ∑ t:PIndex r→Fin (N+1),actualPickedHeightDensity R β m S rows ω (fun q=>(t q).val):=by
  unfold actualRetainedHeightDensity
  have h:=mul_le_mul_of_nonneg_left
    (actualRetainedGroupedTelescope (S.tag ω) (S.weight ω) (retainedRead R m S rows ω) N) hVac
  rw [Finset.mul_sum] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [actualPickedHeightDensity,actualPickedReadSignedDifference]
  rfl

/-- The exact retained physical whole-height source is integrated on its
literal original marginal and one original denominator. The only analytic
cap input is the per-assignment actual signed density for the very same
source, not a separately stipulated bound on the full retained word. -/
theorem actualMarkedRetainedHeightIntegral (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(N d:ℕ)(c C:ℝ)
    (hZ:0<(denominator (n:=n) β m).re)(hc:0<c)(hC:0≤C)
    (hVac:∀ω,0≤gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re)
    (hG:Integrable (actualRetainedHeightDensity R β m S rows N) R.drawMeasure)
    (hH:∀ t:PIndex r→Fin (N+1),Integrable
      (fun ω=>actualPickedHeightDensity R β m S rows ω (fun q=>(t q).val)) R.drawMeasure)
    (hCap:∀ t:PIndex r→Fin (N+1),
      (MeasureTheory.integral R.drawMeasure (fun ω=>actualPickedHeightDensity R β m S rows ω (fun q=>(t q).val)))/
      (denominator (n:=n) β m).re ≤
      C*((OriginalActualCriticalMultistartCount432.maxStart t+1:ℕ):ℝ)^d*
        Real.exp (-c*(OriginalActualCriticalMultistartCount432.maxStart t:ℝ))):
    (MeasureTheory.integral R.drawMeasure (actualRetainedHeightDensity R β m S rows N))/
      (denominator (n:=n) β m).re ≤
      C*∑' s:ℕ,((s+1:ℕ):ℝ)^(d+Fintype.card (PIndex r))*Real.exp (-c*(s:ℝ)):=by
  exact OriginalActualCriticalMultistartCount432.actualHistoryMultistartIntegrated
    R β m N d c C _ _ hZ hc hC hG hH
    (fun ω=>actualRetainedHeightPointwise R β m S rows ω N (hVac ω)) hCap

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPickedReadSignedDifference
#print axioms ActualU08RosterHeightCap432.actualRetainedHeightPointwise
#print axioms ActualU08RosterHeightCap432.actualMarkedRetainedHeightIntegral
