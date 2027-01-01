import SeaIsotropy.Frame

/-! A unit input on a predetermined finite set of slots. The coefficients can depend on every link. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

def Confined (I : Finset (Slot n)) (f : Row n) : Prop :=
  ∀ j, j ∉ I → f j = 0

omit [NeZero n] in
theorem recover {I : Finset (Slot n)} {f : Row n} (hf : Confined I f) :
    synthesis I unitRow f = f := by
  funext j
  by_cases q : j ∈ I
  · simp [synthesis,Finset.sum_apply,unitRow,Matrix.one_apply,q]
  · simp [synthesis,Finset.sum_apply,unitRow,Matrix.one_apply,q,hf j q]

omit [NeZero n] in
theorem restricted_sq (I : Finset (Slot n)) {f : Row n} (hf : ‖col f‖ ≤ 1) :
    ∑ i ∈ I, ‖f i‖^2 ≤ 1 := by
  have e : (∑ i, ‖f i‖^2) = ‖col f‖^2 := (PiLp.norm_sq_eq_of_L2 _ (col f)).symm
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun _ _ _ => sq_nonneg _))
  rw [e]
  nlinarith [norm_nonneg (col f)]

theorem slot_mass (r : FixedRegulator) (I : Finset (Slot r.geometry.n)) :
    massSq r I unitRow = I.card := by simp [massSq,unit_norm]

theorem supported_energy (r : FixedRegulator) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (U : r.gaugeConfig) {I : Finset (Slot r.geometry.n)} {f : Row r.geometry.n}
    (hf : ‖col f‖ ≤ 1) (hi : Confined I f) :
    energy r t f U ≤ aggregate r I unitRow t U := by
  have p := aggregate_bound r I unitRow ht hu U (fun _ => f) (fun _ _ => restricted_sq I hf)
  simpa only [recover hi,bill,slices_energy r ht hu] using p

#print axioms XuGap.SeaIsotropy.Confined
#print axioms XuGap.SeaIsotropy.recover
#print axioms XuGap.SeaIsotropy.restricted_sq
#print axioms XuGap.SeaIsotropy.slot_mass
#print axioms XuGap.SeaIsotropy.supported_energy

end XuGap.SeaIsotropy
