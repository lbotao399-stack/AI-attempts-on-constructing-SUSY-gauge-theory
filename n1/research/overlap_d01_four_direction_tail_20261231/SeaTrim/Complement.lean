import SeaTrim.Projector

/-! The right complement gives an exact split on the same gauge configuration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaSquare
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable {ι : Type*} (I : Finset ι) (F : ι → Row n)
variable {Q : Op n} (q : Cuts U Q k)

include q in
theorem dual_remainder (c : Colour U) (i : ι) :
    ray U c (rightPart F (1-Q) i) = ray U c (F i) - act Q (ray U c (F i)) := by
  rw [← project_ray F q c i]
  have e : SeaRows.dual (rightPart F (1-Q) i) =
      SeaRows.dual (F i) - SeaRows.dual (rightPart F Q i) := by
    rw [rightPart,Matrix.vecMul_sub,Matrix.vecMul_one]
    ext j
    change star (F i j - (F i ᵥ* Q) j) = star (F i j) - star ((F i ᵥ* Q) j)
    rw [star_sub]
  rw [ray,e,map_sub]
  rfl

include q in
theorem orthogonal_parts : perpendicular I (rightPart F Q) (rightPart F (1-Q)) U := by
  intro i _ c hc
  let d : Colour U := ⟨c,hc⟩
  change ⟪ray U d (rightPart F Q i),ray U d (rightPart F (1-Q) i)⟫_ℂ = 0
  rw [dual_remainder F q d i,project_ray F q d i]
  have w (x y : Vec n) : ⟪act Q x,y⟫_ℂ = ⟪x,act Q y⟫_ℂ := by
    simpa only [q.self] using adj_left Q x y
  rw [w,map_sub,← apply_mul,q.idem,sub_self,inner_zero_right]

include q in
theorem split_by : Split I F (rightPart F Q) (rightPart F (1-Q)) k U := by
  refine ⟨?_,orthogonal_parts I F q,LinearMap.range Q.vecMulLinear,
    fun i _ c => projected_in F q c i, (range_dim Q).le.trans q.rank⟩
  intro i
  simp only [rightPart,Matrix.vecMul_sub,Matrix.vecMul_one]
  abel

#print axioms XuGap.SeaTrim.dual_remainder
#print axioms XuGap.SeaTrim.orthogonal_parts
#print axioms XuGap.SeaTrim.split_by

end XuGap.SeaTrim
