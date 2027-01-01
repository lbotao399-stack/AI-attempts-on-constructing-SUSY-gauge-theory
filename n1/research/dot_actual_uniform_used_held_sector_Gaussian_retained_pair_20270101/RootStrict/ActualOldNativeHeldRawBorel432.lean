import ActualOldNativeScheduledRawSixCarryCanonicalUsedHeld432
import ActualOldNativeRawSameLawBorelBondCore432
import ActualOldNativeRawQLocalComplete432

/-! Borel read of original selected physical held field in its actual
finite used coordinates. Fixed measured chart state, selected rows and
frozen field, same original compact exp, no new field sample. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
open MeasureTheory

theorem actualOldNativeHeldExpGroupBorel432:
    Measurable (actualFrameExpGroup: (Fin 3→ℝ)→SU2):=by
  apply Continuous.measurable
  apply (actualOldRawQvecContinuous432.isClosedEmbedding actualOldRawQvecInjective432).isEmbedding.continuous_iff.mpr
  unfold Function.comp qvec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4=>ℝ)).comp
  apply continuous_pi
  intro i
  have hre:∀a b:Fin 2,Continuous (fun v:Fin 3→ℝ=>(fundamental (actualFrameExpGroup v) a b).re):=by
    intro a b
    simp only [actualFrameExpGroupMatrix]
    exact Complex.continuous_re.comp (actualFrameExpEntrySmooth432 a b).continuous
  have him:∀a b:Fin 2,Continuous (fun v:Fin 3→ℝ=>(fundamental (actualFrameExpGroup v) a b).im):=by
    intro a b
    simp only [actualFrameExpGroupMatrix]
    exact Complex.continuous_im.comp (actualFrameExpEntrySmooth432 a b).continuous
  fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ] <;>
    first | exact hre _ _ | exact him _ _

variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
theorem actualOldNativeHeldCoordinateBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)(q:Link n×Fin 3):
    Measurable (fun z:I→ℝ=>actualHeldCoordinate w A g z q):=by
  classical
  unfold actualHeldCoordinate
  split
  · exact measurable_const.add (measurable_const.mul (measurable_pi_apply _))
  · exact measurable_const

theorem actualOldNativeHeldRawFieldBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(g:ℝ)
    (Ubar UF:Config n)(frozen:Link n→Bool):
    Measurable (actualHeldNativeField w A g Ubar UF frozen):=by
  apply measurable_pi_iff.mpr
  intro e
  unfold actualHeldNativeField
  split
  · exact measurable_const
  · apply Measurable.mul _ measurable_const
    apply actualOldNativeHeldExpGroupBorel432.comp
    exact measurable_pi_iff.mpr (fun c=>actualOldNativeHeldCoordinateBorel432 w A g (e,c))

theorem actualOldNativeHeldCompletionBorel432
    (used:Finset I)(unused:I→ℝ):
    Measurable (fun x:used→ℝ=>actualHeldCompletion used x unused):=by
  apply measurable_pi_iff.mpr
  intro i
  unfold actualHeldCompletion
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem actualOldNativeHeldUsedRawFieldBorel432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)(y:ℝ)
    (Ubar UF:Config n)(frozen:Link n→Bool)(used:Finset I)(unused:I→ℝ):
    Measurable (fun x:used→ℝ=>actualHeldNativeField w A (Real.sqrt y)⁻¹ Ubar UF frozen
      (actualHeldCompletion used x unused)):=
  (actualOldNativeHeldRawFieldBorel432 w A (Real.sqrt y)⁻¹ Ubar UF frozen).comp
    (actualOldNativeHeldCompletionBorel432 used unused)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldRawFieldBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldUsedRawFieldBorel432
