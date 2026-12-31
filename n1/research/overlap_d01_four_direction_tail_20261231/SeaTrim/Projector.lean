import SeaTrim.Orthogonal

/-! An arbitrary commuting orthogonal projection can remove directions inside repeated heights. -/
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

structure Cuts (U : Config n) (Q : Op n) (k : ℕ) : Prop where
  self : star Q = Q
  idem : Q * Q = Q
  block : ∀ c : Colour U, Commute Q (heightProjection U c)
  rank : Q.rank ≤ k

def rightPart (Q : Op n) (i : ι) : Row n := F i ᵥ* Q

variable {Q : Op n} (q : Cuts U Q k)

omit [NeZero n] in
theorem range_dim (Q : Op n) :
    Module.finrank ℂ (LinearMap.range Q.vecMulLinear) = Q.rank := by
  have e : Q.vecMulLinear = Qᵀ.mulVecLin := by
    ext i j
    simp
  rw [e,← Matrix.rank_transpose Q]
  rfl

include q in
theorem project_ray (c : Colour U) (i : ι) :
    ray U c (rightPart F Q i) = act Q (ray U c (F i)) := by
  have z : SeaRows.dual (rightPart F Q i) = act Q (SeaRows.dual (F i)) := by
    have e : Qᴴ = Q := q.self
    rw [rightPart,SeaRows.dual,Matrix.star_vecMul,e]
    rfl
  rw [ray,z,← apply_mul,← (q.block c).eq,apply_mul]
  rfl

include q in
theorem projected_in (c : Colour U) (i : ι) :
    painted (rightPart F Q i) c ∈ LinearMap.range Q.vecMulLinear := by
  refine ⟨painted (F i) c,?_⟩
  rw [painted,painted,rightPart,Matrix.vecMulLinear_apply,Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul,(q.block c).eq]

#print axioms XuGap.SeaTrim.Cuts
#print axioms XuGap.SeaTrim.rightPart
#print axioms XuGap.SeaTrim.range_dim
#print axioms XuGap.SeaTrim.project_ray
#print axioms XuGap.SeaTrim.projected_in

end XuGap.SeaTrim
