import SeaRoster.High
import SeaRoster.Assembly
import SeaRoster.Rank

/-! Failure of the high-slot test for a surviving profile needs six distinct low frame columns. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def bottom (U : Config n) (b : ℝ) : Finset (Slot n) :=
  Finset.univ.filter (fun j => energyEigen U j < b^2)

def low (p : Profile U k) (b : ℝ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (p i).val < b)

theorem low_count (p : Profile U k) (b : ℝ) :
    (low p b).card + count (high b) p = k := by
  rw [low, Finset.card_filter,count,← Finset.sum_add_distrib]
  have e (i : Fin k) : (if (p i).val < b then 1 else 0) + (high b (p i)).toNat = 1 := by
    by_cases w : (p i).val < b
    · simp [w,high,not_le.mpr w]
    simp [w,high,le_of_not_gt w]
  simp_rw [e]
  simp

theorem low_rank (p : Profile U k) (fit : Fits p) (b : ℝ) :
    (low p b).card ≤ (bottom U b).card := by
  obtain ⟨e,s⟩ := fit
  apply Finset.card_le_card_of_injOn e
  · intro i h
    have q := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [s i]
      exact pow_lt_pow_left₀ q (height_nonneg (p i).property) (by decide)⟩
  exact e.injective.injOn

theorem six (p : Profile U (2*(d+2))) (b : ℝ)
    (miss : ¬ 2*d ≤ count (high b) p + 1)
    {f : Fin (2*(d+2)) → Row n} {m : ℝ} (nz : slice f p m ≠ 0) :
    6 ≤ (bottom U b).card := by
  have fit : Fits p := by
    by_contra h
    exact nz (overfull f p h m)
  have e := low_count p b
  have q := low_rank p fit b
  omega

#print axioms XuGap.SeaRoster.bottom
#print axioms XuGap.SeaRoster.low
#print axioms XuGap.SeaRoster.low_count
#print axioms XuGap.SeaRoster.low_rank
#print axioms XuGap.SeaRoster.six

end XuGap.SeaRoster
