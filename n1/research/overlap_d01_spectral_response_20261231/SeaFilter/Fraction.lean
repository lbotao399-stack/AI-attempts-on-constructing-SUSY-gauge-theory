import SeaFilter.Window

/-! Deterministic mass and multiplicity bounds. The window may be chosen after the field in these pointwise statements. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

variable {W : Set ℝ} {t : ℝ}

theorem occupancy_bounds (U : Config n) (W : Set ℝ) :
    0 ≤ occupancy U W ∧ occupancy U W ≤ (Fintype.card (Slot n) : ℝ) := by
  have ge (A : Set ℝ) : 0 ≤ occupancy U A :=
    Finset.sum_nonneg (fun c _ => count_nonneg U c)
  exact ⟨ge W, (le_add_of_nonneg_right (ge Wᶜ)).trans_eq (count_split U W)⟩

theorem bulk_min (adm : gaugeDensity β U ≠ 0) (hn : 2 ≤ n)
    (ht : tailLevel W t) (tp : 0 ≤ t) :
    (Fintype.card (Slot n) : ℝ) * rate n - t * (57/8 * occupancy U Wᶜ) ≤
      ∑ c ∈ inWindow U W, bulk U c := by
  have a := (outside adm ht).trans
    (mul_le_mul_of_nonneg_left (window_price adm Wᶜ) tp)
  have b := bulk_floor adm hn
  rw [bulk_sum adm,← window_sum adm W] at b
  linarith only [a,b]

theorem occupancy_min (adm : gaugeDensity β U ≠ 0) (hn : 2 ≤ n)
    (ht : tailLevel W t) (tp : 0 ≤ t) (tu : t < 1) :
    (Fintype.card (Slot n) : ℝ) * ((8/57 * rate n - t)/(1-t)) ≤ occupancy U W := by
  have b := (bulk_min adm hn ht tp).trans (bulk_cap adm W)
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [tu] : 0 < 1-t)]
  linarith only [b,congrArg (t * ·) (count_split U W)]

include h in
theorem inside_min (hn : 2 ≤ n) (ht : tailLevel W t) (tp : 0 ≤ t) :
    (Fintype.card (Slot n) : ℝ) * (rate n - 57/8 * t) ≤ inside U m W := by
  refine le_trans ?_ ((bulk_min h.1 hn ht tp).trans (inside_bulk h W))
  linarith only [mul_le_mul_of_nonneg_left (occupancy_bounds U Wᶜ).2 tp]

#print axioms XuGap.SeaFilter.occupancy_bounds
#print axioms XuGap.SeaFilter.bulk_min
#print axioms XuGap.SeaFilter.occupancy_min
#print axioms XuGap.SeaFilter.inside_min

end XuGap.SeaFilter
