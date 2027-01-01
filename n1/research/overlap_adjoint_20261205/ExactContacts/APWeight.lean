import ExactContacts.DetDifferential
import ExactContacts.FlatAnchor
import XuGap.WardGramPfaffian
import XuGap.PhysicalCongruence
import XuGap.PartitionPositive

/-!
# Absolute density for the unmodified four-antiperiodic denominator
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]
open MeasureTheory XuGap.OriginalMeasure XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01 XuGap.MagneticGrid
open Marked
variable {β r : ℝ} {U V : Config n}

attribute [local instance] slot_nonzero linkProb

theorem ap_square (e : Even n) (a : gaugeDensity β U ≠ 0) :
    vacuum U 0 ^ 2 = (overlap U).det := by
  have c := XuGap.WardGram.pfaffian_square _ (slot_even n) (skew_lifted_charge n)
  rw [charge_orientation e,one_pow,order_det] at c
  rw [XuGap.ActualFiniteSU2OverlapU01.vacuum,XuGap.WardGram.pfaffian_square _ (slot_even _) (skew_majorana _ _ _ a),
    order_det,majoranaMatrix,Matrix.det_mul,← c,one_mul]
  simp [massive]

theorem ap_dominated (e : Even n) (a : gaugeDensity β U ≠ 0) :
    ‖(overlap U).det‖ ≤ ‖vacuum U 0‖ := by
  have z := XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (unitary_factor _ _ a)
  have h : ‖overlap U‖ ≤ 1 := by
    rw [overlap,norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [z,norm_one]
    norm_num
  have b := det_contraction h
  rw [←ap_square e a,norm_pow] at b ⊢
  nlinarith [norm_nonneg (vacuum U 0)]

def apWeight (β : ℝ) (U : Config n) := gaugeDensity β U * ‖vacuum U 0‖

theorem ap_positive (β : ℝ) (U : Config n) : 0 ≤ apWeight β U :=
  mul_nonneg (XuGap.OriginalMeasure.density_nonneg _ _) (norm_nonneg _)

theorem ap_continuous (n : ℕ) [NeZero n] (β : ℝ) :
    Continuous (apWeight (n:=n) β) := by
  have t := actual_weighted_word_continuous β 0 0
    (fun (_:Config n) (j:Fin 0) => Fin.elim0 j) continuous_const (actual_slack_admitted β)
  refine t.norm.congr fun U => ?_
  rw [norm_mul,Complex.norm_of_nonneg (XuGap.OriginalMeasure.density_nonneg _ _),fieldWord_empty]
  rfl

theorem ap_integral (e : Even n) (β : ℝ) :
    ∫ U, apWeight β U ∂linkMeasure n = ‖denominator (n:=n) β 0‖ := by
  have t : denominator (n:=n) β 0 = (↑(∫ U, apWeight β U ∂linkMeasure n) : ℂ) := by
    rw [denominator,← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun A => ?_)
    dsimp only
    by_cases h : gaugeDensity β A = 0
    · simp [apWeight,h]
    have k := Complex.conj_eq_iff_re.mp (vacuum_real β A 0 e h)
    rw [apWeight,Complex.ofReal_mul,←k,Complex.norm_of_nonneg (vacuum_nonnegative _ _ e h 0 le_rfl)]
  rw [t,Complex.norm_of_nonneg (integral_nonneg (ap_positive β))]

end ExactContacts.Radial
