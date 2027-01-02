import ActualOldNativeGraphAlignedFineReadCore432
import OriginalActualRepairCompactAngle851
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp
/-! Exact proof-only rebind of current strict ScheduledPairBorel; retain canonical old graph declarations (CellComplex, gaugeFrame, clippedField, centeredReplica, generatedReference) instead of duplicate namespace imports. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
  XuGap.ActualNativeCurvatureChord851 MeasureTheory
open scoped Matrix
noncomputable section

theorem actualFirstNativeFundamentalContinuous432:Continuous (fundamental:SU2 → Mat2) := by
  unfold fundamental XuGap.ActualSU2HaarU01.mat
  exact continuous_subtype_val.comp continuous_subtype_val

theorem actualFirstNativeCompactClipMeasurable432(d0:ℝ) (χ:ℝ → ℝ) (hχ:Measurable χ):
    Measurable (fun u:SU2=>compactClip u d0 χ) := by
  letI : MeasurableSpace Mat2  :=  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))
  letI : BorelSpace Mat2  :=  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))
  have hfund := actualFirstNativeFundamentalContinuous432
  have he:MeasurableEmbedding (fundamental:SU2 → Mat2) := 
    (hfund.isClosedEmbedding XuGap.ActualSU2HaarU01.mat_injective).measurableEmbedding
  apply he.measurable_comp_iff.mp
  have hch:Continuous chord := by
    unfold chord traceReal fundamental XuGap.ActualSU2HaarU01.mat
    fun_prop
  have hA:Continuous angle := by
    unfold angle
    exact Real.continuous_arccos.comp (Complex.continuous_re.comp
      ((continuous_apply (0:Fin 2)).comp ((continuous_apply (0:Fin 2)).comp hfund)))
  let t := fun u:SU2=>χ (chord u^2/d0^2)
  have ht:Measurable t := hχ.comp ((hch.measurable.pow_const (2:ℕ)).div_const _)
  have hta := ht.mul hA.measurable
  have hs:Measurable (fun u:SU2=>angleScale u (t u)) := by
    unfold angleScale
    exact (Real.continuous_sin.measurable.comp hta).div (Real.continuous_sin.measurable.comp hA.measurable)
  have hq (i j:Fin 2):Measurable (fun u:SU2=>fundamental u i j) := 
    (((continuous_apply j).comp ((continuous_apply i).comp hfund))).measurable
  let a := fun u:SU2=>Real.cos (t u*angle u)
  let b := fun u:SU2=>angleScale u (t u)*(fundamental u 0 0).im
  let c := fun u:SU2=>angleScale u (t u)*(fundamental u 0 1).re
  let d := fun u:SU2=>angleScale u (t u)*(fundamental u 0 1).im
  have ha:Measurable a := Real.continuous_cos.measurable.comp hta
  have hb:Measurable b := hs.mul (Complex.continuous_im.measurable.comp (hq 0 0))
  have hc:Measurable c := hs.mul (Complex.continuous_re.measurable.comp (hq 0 1))
  have hd:Measurable d := hs.mul (Complex.continuous_im.measurable.comp (hq 0 1))
  have hqa:Measurable (fun u:SU2=>quat (a u) (b u) (c u) (d u)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    fin_cases i <;> fin_cases j
    · exact (Complex.continuous_ofReal.measurable.comp ha).add ((Complex.continuous_ofReal.measurable.comp hb).mul_const _)
    · exact (Complex.continuous_ofReal.measurable.comp hc).add ((Complex.continuous_ofReal.measurable.comp hd).mul_const _)
    · exact (Complex.continuous_ofReal.measurable.comp hc).neg.add ((Complex.continuous_ofReal.measurable.comp hd).mul_const _)
    · exact (Complex.continuous_ofReal.measurable.comp ha).sub ((Complex.continuous_ofReal.measurable.comp hb).mul_const _)
  let S: Set SU2 := {u|0<chord u ∧ chord u<2*d0 ∧ d0<1}
  have hS:MeasurableSet S := (measurableSet_lt measurable_const hch.measurable).inter
    ((measurableSet_lt hch.measurable measurable_const).inter (MeasurableSet.const _))
  have hEq: fundamental ∘ (fun u:SU2=>compactClip u d0 χ) =
      S.piecewise (fun u=>quat (a u) (b u) (c u) (d u)) (fun _=>fundamental 1) := by
    funext u
    change fundamental (compactClip u d0 χ)=_
    by_cases h: u∈S
    · rw [Set.piecewise_eq_of_mem S _ _ h]
      unfold compactClip
      have hh:0<chord u ∧ chord u<2*d0 ∧ d0<1 := h
      rw [dif_pos hh,anglePath,unitQuat_fund]
    · rw [Set.piecewise_eq_of_notMem S _ _ h]
      unfold compactClip
      have hh:¬(0<chord u ∧ chord u<2*d0 ∧ d0<1) := h
      rw [dif_neg hh]
  rw [hEq]
  exact hqa.piecewise hS measurable_const
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeCompactClipMeasurable432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 MeasureTheory
noncomputable section
variable {n:ℕ}[NeZero n]
theorem actualFirstNativeSignedTransportMeasurable432(x:Site n) (p:List Step):
    Measurable (fun U:Config n=>signedTransport U x p) := by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons s p ih=>
    have hs:Measurable (fun U:Config n=>stepUnit U x s) := by
      cases s with
      | inl j=>exact measurable_pi_apply (x,j)
      | inr j=>exact (measurable_pi_apply (retreat x j,j)).inv
    exact hs.mul (ih (stepEnd x s))
end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairClippedField851 MeasureTheory
noncomputable section
variable {Z:Type}[MeasurableSpace Z]{n:ℕ}[NeZero n]
theorem actualFirstNativeGaugeFrameMeasurable432(g:Z → Site n → SU2) (U:Z → Config n)
    (hg:Measurable g) (hU:Measurable U):Measurable (fun z=>gaugeFrame (g z) (U z)) := by
  apply measurable_pi_lambda
  intro e
  exact (((measurable_pi_apply e.1).comp hg).mul ((measurable_pi_apply e).comp hU)).mul
    (((measurable_pi_apply (advance e.1 e.2)).comp hg).inv)
theorem actualFirstNativeClippedFieldMeasurable432(U V:Z → Config n)
    (hU:Measurable U) (hV:Measurable V) (d0:ℝ) (χ:ℝ → ℝ) (hχ:Measurable χ):
    Measurable (fun z=>clippedField (U z) (V z) d0 χ) := by
  apply measurable_pi_lambda
  intro e
  let hu:Measurable (fun z=>U z e) := (measurable_pi_apply e).comp hU
  let hv:Measurable (fun z=>V z e) := (measurable_pi_apply e).comp hV
  exact ((actualFirstNativeCompactClipMeasurable432 d0 χ hχ).comp (hu.mul hv.inv)).mul hv
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGaugeFrameMeasurable432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeClippedFieldMeasurable432
