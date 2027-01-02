import ExactContacts.APWeight
import ExactContacts.GaugeOverlap
import ExactContacts.GaugePlaquette

/-!
# Pulling back the antiperiodic density along magnetic link coordinates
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
open XuGap.ActualU1BlockShiftU01
variable (g : Site n → SU2) (A : Config n)

theorem ap_shift (μ : Fin 4) :
    gaugeConj g (shift (seam A) μ) = shift (seam (gaugeMove g A)) μ := by
  rw [gaugeConj_apply,shift_block,shift_block,← gauge_inverse,gaugeMatrix,gaugeMatrix,
    blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply]
  apply congrArg (blockShift (advancePerm μ))
  funext x
  simp only [shiftFiber,seam_eq,seam_move,adjoint_mul,fiberColor_mul,Pi.inv_apply,
    mul_smul_comm,smul_mul_assoc]
  rfl

theorem ap_overlap :
    gaugeConj g (overlap (seam A)) = overlap (seam (gaugeMove g A)) := by
  simp only [overlap,wilsonH,wilsonX,wilsonLap,wilsonDiff,chir,gaugeConj_mul,
    gaugeConj_lift,map_add,map_sub,map_neg,map_smul,map_sum,gaugeConj_one,
    gaugeConj_star,gaugeConj_sign,ap_shift]

theorem ap_gauge (β : ℝ) :
    gaugeDensity β (seam (gaugeMove g A)) = gaugeDensity β (seam A) := by
  unfold gaugeDensity
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => ?_
  simp only [LatticeMove.plaquette_eq,seam_plaq,LatticeMove.weight_conj]

theorem ap_magnitude (e : Even n) (a : gaugeDensity β U ≠ 0) :
    ‖vacuum U 0‖ = Real.sqrt ‖(overlap U).det‖ := by
  rw [←ap_square e a,norm_pow,Real.sqrt_sq (norm_nonneg _)]

theorem ap_invariant (e : Even n) (β : ℝ) :
    apWeight β (seam (gaugeMove g A)) = apWeight β (seam A) := by
  simp only [apWeight,ap_gauge]
  by_cases a : gaugeDensity β (seam A) = 0
  · rw [a,zero_mul,zero_mul]
  have b := (ap_gauge g A β).trans_ne a
  rw [ap_magnitude e b,ap_magnitude e a,←ap_overlap,gaugeConj_det]

end ExactContacts.Radial
