import SeaTranslations.ChangeAxes
import SeaTranslations.PlaneProduct

/-! Recover the full unsquared density from the two-order product using its original nonnegativity. -/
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

variable (p : Equiv.Perm (Fin 4)) (β : ℝ) (U : Config n)

theorem rename_plane (i j : Fin 4) :
    byPlane β (renameLinks p U) i j = byPlane β U (p i) (p j) := by
  simp only [byPlane,face,rename_face]
  exact Equiv.prod_comp (siteAxes p) (fun x => face β U x (p i) (p j))

theorem rename_square :
    gaugeDensity β (renameLinks p U) ^ 2 = gaugeDensity β U ^ 2 := by
  rw [density_square,density_square]
  have h (i j : Fin 4) :
      eitherFace β (renameLinks p U) i j = eitherFace β U (p i) (p j) := by
    simp only [eitherFace,p.injective.eq_iff,rename_plane]
  simp only [h]
  have e (i : Fin 4) := Equiv.prod_comp p (eitherFace β U (p i))
  simp_rw [e]
  exact Equiv.prod_comp p (fun i => ∏ j, eitherFace β U i j)

theorem rename_density :
    gaugeDensity β (renameLinks p U) = gaugeDensity β U := by
  have e := congrArg Real.sqrt (rename_square p β U)
  rwa [Real.sqrt_sq (gauge_density_nonnegative _ _),
    Real.sqrt_sq (gauge_density_nonnegative _ _)] at e

#print axioms XuGap.SeaTranslations.rename_plane
#print axioms XuGap.SeaTranslations.rename_square
#print axioms XuGap.SeaTranslations.rename_density

end XuGap.SeaTranslations
