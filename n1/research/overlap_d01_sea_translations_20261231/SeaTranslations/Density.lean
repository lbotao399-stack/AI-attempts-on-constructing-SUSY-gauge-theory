import SeaTranslations.Corners

/-! Count each unoriented face once. Changing its base point does not change the product over the torus. -/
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
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

def byPlane (β : ℝ) (U : Config n) (i j : Fin 4) :=
  ∏ x : Site n, face β U x i j

theorem planes (β : ℝ) (U : Config n) :
    gaugeDensity β U = ∏ i : Fin 4, ∏ j : Fin 4, if i < j then byPlane β U i j else 1 := by
  rw [gaugeDensity,Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [byPlane,face,h]

theorem swap_plane (β : ℝ) (U : Config n) (i j : Fin 4) :
    byPlane β U i j = byPlane β U j i := by
  unfold byPlane
  exact Finset.prod_congr rfl fun x _ => face_swap β U x i j

theorem common_plane (β : ℝ) (U : Config n) {i j : Fin 4} (e : j ≠ i) :
    byPlane β (mirrored i U) i j = byPlane β U i j := by
  simp only [byPlane,longitudinal β U e]
  exact Equiv.prod_comp ((advancePerm i).trans (reversePerm i)) (fun x => face β U x i j)

theorem mirror_density (μ : Fin 4) (U : Config n) (β : ℝ) :
    gaugeDensity β (mirrored μ U) = gaugeDensity β U := by
  rw [planes,planes]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split
  next h =>
    by_cases hi : i = μ
    · subst μ
      exact common_plane β U h.ne'
    by_cases hj : j = μ
    · subst μ
      rw [swap_plane,common_plane β U h.ne,swap_plane]
    simp only [byPlane,transverse β U hi hj]
    exact Equiv.prod_comp (reversePerm μ) (fun x => face β U x i j)
  rfl

#print axioms XuGap.SeaTranslations.byPlane
#print axioms XuGap.SeaTranslations.planes
#print axioms XuGap.SeaTranslations.swap_plane
#print axioms XuGap.SeaTranslations.common_plane
#print axioms XuGap.SeaTranslations.mirror_density

end XuGap.SeaTranslations
