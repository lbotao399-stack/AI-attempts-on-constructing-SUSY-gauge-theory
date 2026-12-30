import SeaTranslations.Density

/-! Express the square of the density with ordered off-diagonal pairs. No positivity of individual plaquettes is needed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

def upperFace (β : ℝ) (U : Config n) (i j : Fin 4) :=
  if i < j then byPlane β U i j else 1

def eitherFace (β : ℝ) (U : Config n) (i j : Fin 4) :=
  if i = j then 1 else byPlane β U i j

theorem both_orders (β : ℝ) (U : Config n) (i j : Fin 4) :
    eitherFace β U i j = upperFace β U i j * upperFace β U j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [upperFace,eitherFace,h,h.ne,not_lt_of_ge h.le]
  · subst j
    simp [upperFace,eitherFace]
  simp [upperFace,eitherFace,h,h.ne',not_lt_of_ge h.le,swap_plane β U j i]

theorem density_square (β : ℝ) (U : Config n) :
    gaugeDensity β U ^ 2 = ∏ i, ∏ j, eitherFace β U i j := by
  have e : (∏ i, ∏ j, upperFace β U j i) = (∏ i, ∏ j, upperFace β U i j) :=
    Finset.prod_comm
  simp only [both_orders,Finset.prod_mul_distrib,e,sq]
  change _ = (∏ i, ∏ j, upperFace β U i j) * (∏ i, ∏ j, upperFace β U i j)
  rw [planes]
  rfl

#print axioms XuGap.SeaTranslations.upperFace
#print axioms XuGap.SeaTranslations.eitherFace
#print axioms XuGap.SeaTranslations.both_orders
#print axioms XuGap.SeaTranslations.density_square

end XuGap.SeaTranslations
