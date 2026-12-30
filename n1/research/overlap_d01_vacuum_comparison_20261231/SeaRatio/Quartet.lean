import SeaRatio.Determinant

/-! Interior multiplicity for the actual overlap and the vacuum inequality at a repeated height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open OriginalMeasure ActualU1SourceWellDefinedU01
variable {n : ℕ} [NeZero n] (U : Config n) {β : ℝ} (adm : gaugeDensity β U ≠ 0)
theorem located {c : ℝ} (h : c ∈ spectrumRows U) :
    ∃ j, energyEigen U j = c^2 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨j,(Real.sq_sqrt (energy_eigen_nonnegative U j)).symm⟩

theorem cost_eq (m c : ℝ) : cost m c = level (c^2) m := by
  unfold cost level
  ring

include adm

theorem native_multiplicity (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    4 ∣ (Finset.univ.filter (fun j => energyEigen U j = t)).card := by
  obtain ⟨_,_,he⟩ := native_fourth U adm
  exact band_four (energyEigen U) he ht hu

theorem energy_range (j : Slot n) : energyEigen U j ∈ Set.Icc (0:ℝ) 1 := by
  have h : Active β U 1 := ⟨adm,one_pos,le_rfl⟩
  have he : Real.sqrt (energyEigen U j) ∈ spectrumRows U :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  refine ⟨energy_eigen_nonnegative U j,?_⟩
  have b := height_unit h he
  nlinarith [Real.sq_sqrt (energy_eigen_nonnegative U j),Real.sqrt_nonneg (energyEigen U j)]

variable {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
  (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include hx h px py

theorem pf_mono : (vacuum U x).re ≤ (vacuum U y).re := by
  obtain ⟨_,hp,he⟩ := native_fourth U adm
  exact weight_increasing _ (energy_range U adm) hp he hx h px py

theorem pf_level {c : ℝ} (hc : c ∈ spectrumRows U) (hl : 0 < c) (hu : c < 1) :
    (vacuum U x).re * cost y c ≤ (vacuum U y).re * cost x c := by
  obtain ⟨_,hp,he⟩ := native_fourth U adm
  rw [cost_eq,cost_eq]
  exact remove_four _ (energy_range U adm) hp he (sq_pos_of_pos hl)
    (by nlinarith) (located U hc) hx h px py

#print axioms XuGap.SeaRatio.located
#print axioms XuGap.SeaRatio.cost_eq
#print axioms XuGap.SeaRatio.native_multiplicity
#print axioms XuGap.SeaRatio.energy_range
#print axioms XuGap.SeaRatio.pf_mono
#print axioms XuGap.SeaRatio.pf_level

end XuGap.SeaRatio
