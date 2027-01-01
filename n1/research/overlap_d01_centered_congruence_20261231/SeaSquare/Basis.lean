import SeaSquare.Lift

/-! A nonzero word requires independent projected rows, even on a degenerate spectrum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def coloured (f : Fin k → Row n) (p : Profile U k) (i : Fin k) := painted (f i) (p i)

theorem word_free {f : Fin k → Row n} (nz : fieldWord U x k f ≠ 0) :
    LinearIndependent ℂ f := by
  by_contra h
  have z := (ExteriorAlgebra.ιMulti ℂ (M:=Row n) k).map_linearDependent f h
  apply nz
  rw [← field_read,blade,z,map_zero]

theorem raw_free {f : Fin k → Row n} {p : Profile U k} (nz : slice f p x ≠ 0) :
    LinearIndependent ℂ (coloured f p) :=
  word_free (U:=U) (x:=x) nz

include a in
theorem packet_free {f : Fin (2*d) → Row n} {p : Profile U (2*d)}
    (nz : packet f p x ≠ 0) : LinearIndependent ℂ (coloured f p) := by
  have e : coloured (liftRow U ∘ f) p = (splitRoot U).vecMulLinear ∘ coloured f p := by
    funext i
    simp only [coloured,painted,Function.comp_apply,liftRow,Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul,(split_height a (p i)).eq]
  have v := raw_free (x:=x) (f:=liftRow U ∘ f) (p:=p) nz
  rw [e] at v
  exact LinearIndependent.of_comp _ v

#print axioms XuGap.SeaSquare.coloured
#print axioms XuGap.SeaSquare.word_free
#print axioms XuGap.SeaSquare.raw_free
#print axioms XuGap.SeaSquare.packet_free

end XuGap.SeaSquare
