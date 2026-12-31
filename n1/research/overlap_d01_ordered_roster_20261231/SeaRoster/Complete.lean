import SeaRoster.Rank

/-! Resolution of the ordered word before any absolute value. -/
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
theorem all_painted (U : Config n) (f : Row n) :
    ∑ c : Colour U, painted f c = f := by
  change ∑ c : ↥(spectrumRows U), f ᵥ* heightProjection U c.val = f
  rw [← Finset.sum_subtype (spectrumRows U) (by simp) (fun c => f ᵥ* heightProjection U c)]
  calc
    _ = f ᵥ* (∑ c ∈ spectrumRows U, heightProjection U c) := by
      funext i
      simp only [Finset.sum_apply, Matrix.vecMul,dotProduct,Matrix.sum_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = f := by rw [spectral_partition,Matrix.vecMul_one]

theorem complete (U : Config n) (f : Fin k → Row n) (m : ℝ) :
    ∑ p : Profile U k, slice f p m = fieldWord U m k f := by
  have h := word_sum (U:=U) (x:=m) (fun i (c : Colour U) => painted (f i) c)
    (fun _ => Finset.univ)
  simp only [Fintype.piFinset_univ,all_painted] at h
  exact h.symm

#print axioms XuGap.SeaRoster.all_painted
#print axioms XuGap.SeaRoster.complete

end XuGap.SeaRoster
