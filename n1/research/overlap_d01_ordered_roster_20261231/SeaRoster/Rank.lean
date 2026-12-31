import SeaRoster.Colour

/-! A nonzero coefficient assigns distinct frame columns even at repeated heights. -/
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
theorem word_sum {ι : Type} (v : Fin k → ι → Row n) (A : Fin k → Finset ι) :
    fieldWord U x k (fun i => ∑ j ∈ A i, v i j) =
      ∑ r ∈ Fintype.piFinset A, fieldWord U x k (fun i => v i (r i)) := by
  let b := (ExteriorAlgebra.ιMulti ℂ (M:=Row n) k).toMultilinearMap
  simp_rw [← field_read]
  exact (congrArg (fieldKet U x) (b.map_sum_finset v A)).trans (map_sum _ _ _)

theorem overfull (f : Fin k → Row n) (p : Profile U k) (bad : ¬ Fits p) (m : ℝ) :
    slice f p m = 0 := by
  let A (i : Fin k) := Finset.univ.filter (fun j => energyEigen U j = (p i).val^2)
  let v (i : Fin k) (j : Slot n) := (f i ᵥ* energyFrame U) j • (star (energyFrame U)) j
  unfold slice
  simp_rw [frame_sum]
  rw [word_sum (U:=U) v A]
  apply Finset.sum_eq_zero
  intro r hr
  have miss : ¬ Function.Injective r :=
    fun h => bad ⟨⟨r,h⟩,fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr i)).2⟩
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp miss
  let B := ExteriorAlgebra.ιMulti ℂ (M:=Row n) k
  let w (i : Fin k) := star (energyFrame U) (r i)
  have z := B.map_eq_zero_of_eq w (i:=i) (j:=j) (by simp [w,eq]) ne
  rw [← field_read]
  change fieldKet U m (B.toMultilinearMap (fun i => (f i ᵥ* energyFrame U) (r i) • w i)) = _
  rw [MultilinearMap.map_smul_univ]
  change fieldKet U m (_ • B w) = _
  rw [z,smul_zero,map_zero]

#print axioms XuGap.SeaRoster.word_sum
#print axioms XuGap.SeaRoster.overfull

end XuGap.SeaRoster
