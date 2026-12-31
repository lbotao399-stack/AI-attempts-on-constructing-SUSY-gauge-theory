import SeaRoster.Six

/-! Only low columns seen by at least one of the physical rows need to be counted. -/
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
def seen (U : Config n) (f : Fin k → Row n) (b : ℝ) :=
  (bottom U b).filter (fun j => ∃ i, (f i ᵥ* energyFrame U) j ≠ 0)

theorem live (f : Fin k → Row n) (p : Profile U k) {m : ℝ} (nz : slice f p m ≠ 0) :
    ∃ e : Fin k ↪ Slot n, ∀ i, energyEigen U (e i) = (p i).val^2 ∧
      (f i ᵥ* energyFrame U) (e i) ≠ 0 := by
  let A (i : Fin k) := Finset.univ.filter (fun j => energyEigen U j = (p i).val^2)
  let v (i : Fin k) (j : Slot n) := (f i ᵥ* energyFrame U) j • (star (energyFrame U)) j
  unfold slice at nz
  simp_rw [frame_sum] at nz
  rw [word_sum (U:=U) v A] at nz
  obtain ⟨r,hr,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  let B := ExteriorAlgebra.ιMulti ℂ (M:=Row n) k
  let w (i : Fin k) := star (energyFrame U) (r i)
  rw [← field_read] at t
  change fieldKet U m (B.toMultilinearMap (fun i => (f i ᵥ* energyFrame U) (r i) • w i)) ≠ _ at t
  rw [MultilinearMap.map_smul_univ] at t
  change fieldKet U m ((∏ i, (f i ᵥ* energyFrame U) (r i)) • B w) ≠ _ at t
  have inj : Function.Injective r := by
    intro i j e
    by_contra h
    have z := B.map_eq_zero_of_eq w (i:=i) (j:=j) (by simp [w,e]) h
    exact t (by rw [z,smul_zero,map_zero])
  refine ⟨⟨r,inj⟩,fun i => ⟨(Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr i)).2,?_⟩⟩
  intro h
  have z : (∏ i, (f i ᵥ* energyFrame U) (r i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h
  exact t (by rw [z,zero_smul,map_zero])

theorem seen_rank (f : Fin k → Row n) (p : Profile U k) (b : ℝ)
    {m : ℝ} (nz : slice f p m ≠ 0) : (low p b).card ≤ (seen U f b).card := by
  obtain ⟨e,h⟩ := live f p nz
  apply Finset.card_le_card_of_injOn e
  · intro i u
    have q := (Finset.mem_filter.mp u).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,i,(h i).2⟩
    rw [(h i).1]
    exact pow_lt_pow_left₀ q (height_nonneg (p i).property) (by decide)
  exact e.injective.injOn

#print axioms XuGap.SeaRoster.seen
#print axioms XuGap.SeaRoster.live
#print axioms XuGap.SeaRoster.seen_rank

end XuGap.SeaRoster
