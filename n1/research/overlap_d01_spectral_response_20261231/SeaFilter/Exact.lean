import SeaFilter.Mistakes

/-! Lossless compression means perfect sign recovery up to null sets of the measured product. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)

include hs

theorem missed_iff {q : Test} :
    mistakes s a b q = 0 ↔ q =ᵐ[productLaw s a b] polarity a b := by
  haveI := product_finite hs a b
  rw [mistakes,measureReal_eq_zero_iff,Filter.EventuallyEq,ae_iff]

include hm

theorem universal_ceiling : recovered s x i l a b m ≤ amplitude s / 2 := by
  obtain ⟨_,_,_,h⟩ := (best_prediction hs x i l a b hm).1
  have h' : 0 ≤ (amplitude s / 2 - recovered s x i l a b m) / 2 := by
    rw [← h]
    exact measureReal_nonneg
  linarith only [h']

theorem exact_iff :
    recovered s x i l a b m = amplitude s / 2 ↔
      ∃ q : Test, Measurable[m] q ∧ binary q ∧ q =ᵐ[productLaw s a b] polarity a b := by
  have h := best_prediction hs x i l a b hm
  constructor
  · intro e
    obtain ⟨q,hq,bq,t⟩ := h.1
    rw [e,sub_self,zero_div] at t
    exact ⟨q,hq,bq,(missed_iff hs a b).mp t⟩
  · rintro ⟨q,hq,bq,e⟩
    have t := h.2 (show 0 ∈ costs s a b m from ⟨q,hq,bq,(missed_iff hs a b).mpr e⟩)
    linarith only [t,universal_ceiling hs x i l a b hm]

theorem sign_suffices (h : Measurable[m] (polarity a b)) :
    recovered s x i l a b m = amplitude s / 2 ∧
    IsGreatest (positive_scores s (outgoing s x i l b) (mateAt s x l a) (record s x i m))
      (amplitude s / 4) := by
  have e := (exact_iff hs x i l a b hm).mpr ⟨_,h,two_values a b,Filter.EventuallyEq.rfl⟩
  have t := positive_best hs x i l a b hm
  rw [e,show amplitude s / 2 / 2 = amplitude s / 4 by ring] at t
  exact ⟨e,t⟩

#print axioms XuGap.SeaFilter.missed_iff
#print axioms XuGap.SeaFilter.universal_ceiling
#print axioms XuGap.SeaFilter.exact_iff
#print axioms XuGap.SeaFilter.sign_suffices

end XuGap.SeaFilter
