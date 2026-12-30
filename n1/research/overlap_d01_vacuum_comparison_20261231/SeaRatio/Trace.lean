import SeaRatio.Wilson

/-! Trace control from the actual Wilson second moment. -/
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
open ActualU1AdmittedPolarityU01
variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (adm : gaugeDensity β U ≠ 0)

omit [NeZero n] in
theorem trace_rms (A : Op n) (ht : square A = 13 * (Fintype.card (Slot n) : ℝ)) :
    (Matrix.trace A).re ≤ Real.sqrt 13 * (Fintype.card (Slot n) : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have hp : 0 < Real.sqrt 13 := by positivity
  have t (j : Slot n) : 2 * Real.sqrt 13 * (A j j).re ≤ 13 + columnMass A j := by
    have t₁ : ‖A j j‖ ^ 2 ≤ columnMass A j :=
      Finset.single_le_sum (f := fun i => ‖A i j‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith only [hs,t₁,sq_nonneg (‖A j j‖ - Real.sqrt 13),
      mul_le_mul_of_nonneg_left (Complex.re_le_norm (A j j)) hp.le]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun j _ => t j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (∑ j, columnMass A j) = _ from ht] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.sqrt 13)
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum]
  nlinarith only [e,congrArg (fun x => x * (Fintype.card (Slot n) : ℝ)) hs]

include adm

theorem rotor_product : rotorH U * absoluteH U = wilsonX U := by
  rw [rotorH,absoluteH,mul_assoc chir,← mul_assoc (ActualFiniteSU2OverlapU01.polarity _),← (sign_commutes _).eq,
    mul_assoc (wilsonH U),actual_polarity_square β U adm,mul_one]
  change (actualWilsonFrame U).chir * ((actualWilsonFrame U).chir * wilsonX U) = _
  rw [← mul_assoc,(actualWilsonFrame U).chirSq,one_mul]

theorem rotor_isometry : star (rotorH U) * rotorH U = 1 := by
  rw [rotorH,star_mul,actual_polarity_star β U adm,actual_chir_star,mul_assoc,
    ← mul_assoc chir,show (chir : Op n) * chir = 1 from (actualWilsonFrame U).chirSq,one_mul,
    actual_polarity_square β U adm]

theorem abs_trace_bound (hn : 2 ≤ n) :
    (Matrix.trace (absoluteH U)).re ≤ Real.sqrt 13 * (Fintype.card (Slot n) : ℝ) := by
  apply trace_rms
  rw [← wilson_square hn U,← rotor_product adm,square_unitary _ _ (rotor_isometry adm)]

#print axioms XuGap.SeaRatio.trace_rms
#print axioms XuGap.SeaRatio.rotor_product
#print axioms XuGap.SeaRatio.rotor_isometry
#print axioms XuGap.SeaRatio.abs_trace_bound

end XuGap.SeaRatio
