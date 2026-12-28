import XuGap.ActualD01OriginalMaskedLinearity
import XuGap.ActualD01HeightProjectionSum
namespace XuGap.ActualD01MaskedBinSum
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01HistoryWindow ActualD01OriginalMaskedLinearity
open ActualD01HeightProjectionSum ActualD01PhysicalVariation ActualD01SpectralProjection
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
theorem masked_density_zero_mask (f g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r (fun _=>0) f g) ω=0 := by
  unfold historyDensity maskedRows
  rw [Matrix.vecMul_zero,original_two_word_bra]
  simp
/-- Pointwise linearity in a finite sum of literal masks; no independence,
invertibility, or measurable spectral label choice is required. -/
theorem masked_density_finite_sum {ι:Type*} (S:Finset ι) (E:ι → Ω → Op r.geometry.n)
    (f g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r (fun x=>∑ i∈S,E i x) f g) ω=
      ∑ i∈S,historyDensity r h 2 (maskedRows r (E i) f g) ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using masked_density_zero_mask r h f g ω
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [masked_density_add_mask r h (E i) (fun x=>∑ j∈S,E j x) f g ω,ih]
/-- Original bin density equals the exact sum of distinct-height densities in
that bin at each record. The finite index set is only used pointwise; it is
not assumed measurable as a chosen spectral enumeration. -/
theorem original_bin_density_sum (a b:ℝ) (ha:0≤a) (hab:a≤b)
    (f g:Ω → r.slots → ℂ) (ω:Ω):
    historyDensity r h 2 (maskedRows r
      (fun x=>lowProjection (h.links x) b-lowProjection (h.links x) a) f g) ω=
    ∑ c∈actualHeightSet r (h.links ω) b \ actualHeightSet r (h.links ω) a,
      historyDensity r h 2 (maskedRows r (fun x=>heightProjection (h.links x) c) f g) ω := by
  let S:=actualHeightSet r (h.links ω) b \ actualHeightSet r (h.links ω) a
  have hb:=low_projection_difference r (h.links ω) a b ha hab
  calc
    _=historyDensity r h 2 (maskedRows r (fun x=>∑ c∈S,heightProjection (h.links x) c) f g) ω:=by
      unfold historyDensity maskedRows
      dsimp only
      rw [hb]
    _=_:=masked_density_finite_sum r h S (fun c x=>heightProjection (h.links x) c) f g ω
#print axioms masked_density_zero_mask
#print axioms masked_density_finite_sum
#print axioms original_bin_density_sum
end
end XuGap.ActualD01MaskedBinSum
