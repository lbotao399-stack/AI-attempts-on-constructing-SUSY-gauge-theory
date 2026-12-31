import SeaFour.Result

/-! An independent spectral label at each physical insertion. -/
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
abbrev Colour (U : Config n) := ↥(spectrumRows U)
abbrev Profile (U : Config n) (k : ℕ) := Fin k → Colour U

def painted (f : Row n) (c : Colour U) : Row n :=
  f ᵥ* heightProjection U c

def slice (f : Fin k → Row n) (p : Profile U k) (m : ℝ) : ℂ :=
  fieldWord U m k (fun i => painted (f i) (p i))

def Fits (p : Profile U k) : Prop :=
  ∃ e : Fin k ↪ Slot n, ∀ i, energyEigen U (e i) = (p i).val^2

theorem frame_sum (f : Row n) (c : Colour U) :
    painted f c =
      ∑ j ∈ Finset.univ.filter (fun i => energyEigen U i = c.val^2),
        (f ᵥ* energyFrame U) j • (star (energyFrame U)) j := by
  funext l
  rw [painted,heightProjection,energyMask,spec,← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul,Matrix.vecMul,dotProduct,Finset.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.vecMul_diagonal]
  by_cases h : energyEigen U j = c.val^2 <;> simp [h]

#print axioms XuGap.SeaRoster.Colour
#print axioms XuGap.SeaRoster.Profile
#print axioms XuGap.SeaRoster.painted
#print axioms XuGap.SeaRoster.slice
#print axioms XuGap.SeaRoster.Fits
#print axioms XuGap.SeaRoster.frame_sum

end XuGap.SeaRoster
