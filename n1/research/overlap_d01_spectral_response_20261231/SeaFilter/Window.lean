import SeaFilter.Distribution

/-! A deterministic response on any window containing all heights above a prescribed bell threshold. -/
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

def inWindow (U : Config n) (W : Set ℝ) : Finset ℝ :=
  (spectrumRows U).filter (· ∈ W)

def occupancy (U : Config n) (W : Set ℝ) : ℝ :=
  ∑ c ∈ inWindow U W, count U c

def inside (U : Config n) (m : ℝ) (W : Set ℝ) : ℝ :=
  ∑ c ∈ inWindow U W, response U m c

def tailLevel (W : Set ℝ) (t : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c ≤ 1 → c ∉ W → bell c ≤ t

theorem mem_window {U : Config n} {c : ℝ} {W : Set ℝ} (hc : c ∈ inWindow U W) :
    c ∈ spectrumRows U ∧ c ∈ W := Finset.mem_filter.mp hc

theorem split_window (U : Config n) (W : Set ℝ) (f : ℝ → ℝ) :
    (∑ c ∈ inWindow U W, f c) + (∑ c ∈ inWindow U Wᶜ, f c) = ∑ c ∈ spectrumRows U, f c := by
  have e : inWindow U Wᶜ = (spectrumRows U).filter (fun c => c ∉ W) := by
    ext c
    simp [inWindow]
  rw [e]
  exact Finset.sum_filter_add_sum_filter_not (spectrumRows U) (· ∈ W) f

theorem count_split (U : Config n) (W : Set ℝ) :
    occupancy U W + occupancy U Wᶜ = (Fintype.card (Slot n) : ℝ) := by
  rw [← count_all U,occupancy,occupancy,split_window]

theorem outside (adm : gaugeDensity β U ≠ 0) {t : ℝ} {W : Set ℝ}
    (ht : tailLevel W t) :
    ∑ c ∈ inWindow U Wᶜ, bulk U c ≤ t * ∑ c ∈ inWindow U Wᶜ, magnitude U c := by
  have ha : Active β U 1 := ⟨adm,by norm_num,le_rfl⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨hc,he⟩ := mem_window hc
  exact mul_le_mul_of_nonneg_right (ht c (height_nonneg hc) (height_unit ha hc) he)
    (magnitude_nonneg adm _)

theorem window_sum (adm : gaugeDensity β U ≠ 0) (W : Set ℝ) :
    (∑ c ∈ inWindow U W, bulk U c) + (∑ c ∈ inWindow U Wᶜ, bulk U c) = signal U 1 := by
  rw [← bulk_sum adm,split_window]

theorem window_price (adm : gaugeDensity β U ≠ 0) (W : Set ℝ) :
    ∑ c ∈ inWindow U W, magnitude U c ≤ 57/8 * occupancy U W := by
  rw [occupancy,Finset.mul_sum]
  exact Finset.sum_le_sum (fun c _ => (magnitude_bounds adm c).2)

theorem bulk_cap (adm : gaugeDensity β U ≠ 0) (W : Set ℝ) :
    ∑ c ∈ inWindow U W, bulk U c ≤ 57/8 * occupancy U W := by
  rw [occupancy,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ hc => (bulk_bounds adm (mem_window hc).1).2)

include h in
theorem inside_bulk (W : Set ℝ) :
    ∑ c ∈ inWindow U W, bulk U c ≤ inside U m W :=
  Finset.sum_le_sum (fun _ hc => (response_bounds h (mem_window hc).1).1)

#print axioms XuGap.SeaFilter.inWindow
#print axioms XuGap.SeaFilter.occupancy
#print axioms XuGap.SeaFilter.inside
#print axioms XuGap.SeaFilter.tailLevel
#print axioms XuGap.SeaFilter.mem_window
#print axioms XuGap.SeaFilter.split_window
#print axioms XuGap.SeaFilter.count_split
#print axioms XuGap.SeaFilter.outside
#print axioms XuGap.SeaFilter.window_sum
#print axioms XuGap.SeaFilter.window_price
#print axioms XuGap.SeaFilter.bulk_cap
#print axioms XuGap.SeaFilter.inside_bulk

end XuGap.SeaFilter
