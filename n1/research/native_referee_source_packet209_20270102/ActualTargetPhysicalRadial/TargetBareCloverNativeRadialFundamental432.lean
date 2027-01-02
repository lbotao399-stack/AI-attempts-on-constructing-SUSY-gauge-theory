import TargetBareCloverRadialDirectThin432
import ActualOldFrameExpGroupCore432

/-! The literal target radial compact diagonal link is exactly the same
fundamental matrix as the actual original native entire frame-exp on
the pure third iσ color coordinate. This is equality of actual compact
matrices, not only a derivative or a Lie algebra normalization guess. -/
namespace TargetBareClover
open Matrix Complex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section

theorem actualNativeRadialPhaseFundamental432 (t:ℝ):
    fundamental (actualFrameExpGroup (Pi.single (2:Fin 3) t)) =
      (radialPhase t).val := by
  have hs : (∑a:Fin 3, (Pi.single (2:Fin 3) t a)^2)=t^2:=by
    rw [Finset.sum_eq_single 2]
    · simp
    · intro a _ ha;simp [Pi.single_eq_of_ne ha]
    · simp
  have hsin : actualFrameSincSeries (t^2)*t=Real.sin t:=by
    by_cases ht:t=0
    · simp [ht]
    · rw [actualFrameSincSquareEval t ht]
      field_simp
  have hneg:Complex.exp (-((t:ℂ)*I))=(Real.cos t:ℂ)-(Real.sin t:ℂ)*I:=by
    rw [show -((t:ℂ)*I)=(-(t:ℂ))*I by ring,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,hs,actualFrameCosSquareEval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quat,radialPhase,Pi.single_apply,hsin,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,hneg] <;>
    ring

end
end TargetBareClover
#print axioms TargetBareClover.actualNativeRadialPhaseFundamental432
