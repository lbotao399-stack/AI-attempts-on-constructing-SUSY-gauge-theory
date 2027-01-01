import SeaRatio.Vacuum
import SeaRatio.Compare

/-! The spectral product is a polynomial fourth power in the original finite regulator. -/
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
theorem energy_gram_det (d : Slot n → ℝ) :
    (spec (energyFrame U) d).det = ((∏ j, d j : ℝ) : ℂ) := by
  have e := congrArg Matrix.det (energyFrame_unitary_left U)
  rw [Matrix.det_mul, Matrix.det_one] at e
  rw [spec,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Complex.ofReal_prod,
    mul_comm (_ * _),← mul_assoc,e,one_mul]

include adm

theorem spectrum_gram (m : ℝ) (hm : 0 < m) (hu : m ≤ 1) :
    star (massive U m) * massive U m =
      spec (energyFrame U) (fun i => level (energyEigen U i) m) := by
  have h : Active β U m := ⟨adm,hm,hu⟩
  have e : (fun i => level (energyEigen U i) m) =
      (m^2 : ℝ) • (1 : Slot n → ℝ) + (1 - m^2 : ℝ) • energyEigen U := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,level]
    ring
  rw [mass_square h,e,spec_add,spec_smul,spec_smul,spec_one _ (energyFrame_unitary_right U),
    energy_spectral U]

theorem gram_product (m : ℝ) (hm : 0 < m) (hu : m ≤ 1) :
    (vacuum U m).re ^ 4 = ∏ j, level (energyEigen U j) m := by
  apply Complex.ofReal_injective
  rw [gram_fourth U adm,spectrum_gram U adm m hm hu,energy_gram_det]

theorem native_fourth :
    ∃ P : Polynomial ℂ, (∀ m : ℝ, P.eval (m:ℂ) = ((vacuum U m).re:ℂ)) ∧
      P^4 = ∏ j, parcel (energyEigen U j) := by
  obtain ⟨P,_,e⟩ := vacuum_deg U
  have f (m : ℝ) : P.eval (m:ℂ) = ((vacuum U m).re:ℂ) := by rw [e,real_vacuum U adm]
  exact ⟨P,f,extend_fourth _ f (gram_product U adm)⟩

theorem all_masses (m : ℝ) : (vacuum U m).re ^ 4 = ∏ j, level (energyEigen U j) m := by
  obtain ⟨_,hp,he⟩ := native_fourth U adm
  exact fourth_root _ hp he m

#print axioms XuGap.SeaRatio.energy_gram_det
#print axioms XuGap.SeaRatio.spectrum_gram
#print axioms XuGap.SeaRatio.gram_product
#print axioms XuGap.SeaRatio.native_fourth
#print axioms XuGap.SeaRatio.all_masses

end XuGap.SeaRatio
