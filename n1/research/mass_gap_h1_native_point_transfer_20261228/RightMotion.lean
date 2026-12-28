import D4Bridge.RightTails
import D4Bridge.PolynomialPairs
import XuGap.PhysicalBand
import XuGap.SmoothInput

/-! Translations of a local polynomial are norm continuous as maps
from any fixed input band to the full Hilbert space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H}
    {F G : CoreField S.resolution.smooth}

theorem mapped_input (F : CoreField S.resolution.smooth) (d : ℝ) (x : Momentum) :
    ((S.shiftSymmetry x).map F).inputOp d = S.transport x (F.inputOp d) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [S.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    CoreField.input_value,CoreField.input_value]
  have t : (S.input d).includeBand (S.move (-x) v) =
      S.translate (-x) ((S.input d).includeBand v) := by
    apply Subtype.ext
    exact congrArg (fun A : H →L[ℂ] H => A v) (S.U_cut (splitPosition (-x)) d).symm.eq
  rw [t]
  rfl

theorem mapped_tight (h : ActualSeminormRegular S F.act) (d : ℝ) :
    outputTight S (fun x => ((S.shiftSymmetry x).map F).inputOp d) := by
  obtain ⟨n,C,hC,b⟩ := h 3
  apply third_tight (K:=C * (1+(↑(⌊d⌋₊+1:ℕ):ℝ))^n) (by positivity)
  intro x v
  let y := (S.input d).includeBand v
  refine ⟨S.translate x (F.act (S.translate (-x) y)),rfl,?_⟩
  rw [actualTranslate_p_eq,mul_assoc]
  refine (b _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [actualTranslate_p_eq]
  exact (S.input d).bound n v

theorem mapped_compression (F : CoreField S.resolution.smooth) (d E : ℝ) (x : Momentum) :
    S.cut E * ((S.shiftSymmetry x).map F).inputOp d =
      S.bandWave E x * F.inputOp d * S.bandWave d (-x) := by
  have a : Commute (S.move x) (S.cut E) := S.U_cut _ _
  have b : Commute (S.move (-x)) (S.cut d) := S.U_cut _ _
  have c : F.inputOp d * S.cut d = F.inputOp d := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.mul_apply,CoreField.input_value,CoreField.input_value,
      S.include_twice le_rfl]
  rw [mapped_input,S.transport_apply,JointSpectrum.bandWave,JointSpectrum.bandWave,
    b.eq,← mul_assoc _ (S.cut d),mul_assoc _ (F.inputOp d) (S.cut d),c]
  simp only [← mul_assoc,a.eq]

theorem mapped_continuous (h : ActualSeminormRegular S F.act) {d : ℝ} (hd : 0 ≤ d) :
    Continuous (fun x => ((S.shiftSymmetry x).map F).inputOp d) := by
  have a := mapped_tight h d
  refine continuous_iff_continuousAt.mpr fun x => output_limit a ?_ ?_
  · exact fun ε he => (a ε he).mono fun _ ht _ => ht x
  intro n _
  simp_rw [mapped_compression]
  exact (((S.bandWave_cont (show (0:ℝ) ≤ n by positivity)).mul continuous_const).mul
    ((S.bandWave_cont hd).comp continuous_neg)).continuousAt.tendsto

#print axioms XuGap.NativeSchwartz.mapped_input
#print axioms XuGap.NativeSchwartz.mapped_tight
#print axioms XuGap.NativeSchwartz.mapped_compression
#print axioms XuGap.NativeSchwartz.mapped_continuous
end XuGap.NativeSchwartz
