import SeaFour.Minor

/-! Apply cancellation in the native spectral frame, before admitting any selection of matching contributions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
variable (f g h k : Row n) (ax : Active β U x)
def slotLine (U : Config n) (m c : ℝ) (f g : Row n) :=
  piece U (SeaRows.raw U m) f g c

theorem slot_sum (U : Config n) (m c : ℝ) :
    slotLine U m c f g =
    ∑ j ∈ Finset.univ.filter (fun i => energyEigen U i = c^2),
      (f ᵥ* energyFrame U) j *
        (star (energyFrame U) *ᵥ ((SeaRows.raw U m * -ActualFiniteSU2OverlapU01.charge) *ᵥ g)) j := by
  rw [slotLine,piece,line,mul_assoc,← Matrix.mulVec_mulVec,
    heightProjection,energyMask,spec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_vecMul,dotProduct,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.vecMul_diagonal]
  by_cases h : energyEigen U i = c^2 <;> simp [h]

theorem rank_two (U : Config n) (m : ℝ) (v : copies U c = 2) :
    ∃ a b s t : Row n → ℂ, ∀ f g, slotLine U m c f g = a f * s g + b f * t g := by
  obtain ⟨i,j,p,h⟩ := Finset.card_eq_two.mp v
  refine ⟨fun f => (f ᵥ* energyFrame U) i,fun f => (f ᵥ* energyFrame U) j,
    fun g => (star (energyFrame U) *ᵥ ((SeaRows.raw U m * -ActualFiniteSU2OverlapU01.charge) *ᵥ g)) i,
    fun g => (star (energyFrame U) *ᵥ ((SeaRows.raw U m * -ActualFiniteSU2OverlapU01.charge) *ᵥ g)) j,?_⟩
  intro f g
  rw [slot_sum,h,Finset.sum_pair p]

include ax in
theorem rank_two_cancel (v : copies U c = 2) :
    bracket (slotLine U x c) f g h k = 0 :=
  cancellation _ (fun i j => flip_piece ax (energy_raw ax) (raw_charge ax) i j c)
    (rank_two U x v) f g h k

#print axioms XuGap.SeaFour.slotLine
#print axioms XuGap.SeaFour.slot_sum
#print axioms XuGap.SeaFour.rank_two
#print axioms XuGap.SeaFour.rank_two_cancel

end XuGap.SeaFour
