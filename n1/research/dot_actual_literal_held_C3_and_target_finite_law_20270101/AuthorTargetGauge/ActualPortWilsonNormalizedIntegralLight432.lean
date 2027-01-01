import ActualPortWilsonWeightLight432
import ActualPortSU2ProductHaarLight432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact integrated standard Wilson finite law after changing only
the defining matrix group coordinates. The same cutoff and observable
are transported. The fixed positive face-count factor cancels from
the quotient. This does not equate the native modified RG action. -/
namespace Paper
open YM YM.Lattice MeasureTheory
noncomputable section
set_option maxHeartbeats 600000

local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩

def actualPortTargetWilsonIntegral432 (N:ℕ+)(β:ℝ)(c:TargetMatrixSU2→ℝ)
    (F:TargetNativeGaugeField N→ℂ):ℂ :=
  ∫U,(actualPortTargetWilsonWeight432 β c U:ℂ)*F U ∂actualPortTargetGaugeMeasureLight432 N

def actualPortNativeWilsonIntegral432 (N:ℕ+)(β:ℝ)(c:TargetMatrixSU2→ℝ)
    (F:TargetNativeGaugeField N→ℂ):ℂ :=
  ∫U:YM.Wilson.Config YM.CF.SU.group N,
    (YM.Wilson.bare β U * (∏p:YM.Lattice.Face (ZMod N.val),
      c (actualPortSU2MatrixEquiv432 (YM.Lattice.faceValue U p))):ℝ) *
      F (actualPortNativeGaugeField432 U) ∂YM.Wilson.prior YM.CF.SU.group N

theorem actualPortWilsonIntegralTransport432 (N:ℕ+)(β:ℝ)(c:TargetMatrixSU2→ℝ)
    (F:TargetNativeGaugeField N→ℂ)
    (hF:AEStronglyMeasurable (fun U:TargetNativeGaugeField N =>
      (actualPortTargetWilsonWeight432 β c U:ℂ)*F U) (actualPortTargetGaugeMeasureLight432 N)) :
    actualPortTargetWilsonIntegral432 N β c F =
      (Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod N.val)):ℝ)):ℂ)*
      actualPortNativeWilsonIntegral432 N β c F := by
  have hm:=actualPortSU2ProductHaarLight432 N
  unfold actualPortTargetWilsonIntegral432 actualPortNativeWilsonIntegral432
  rw [←hm.map_eq,integral_map hm.measurable.aemeasurable]
  · simp_rw [actualPortNativeWilsonWeight432,Complex.ofReal_mul,mul_assoc]
    exact integral_const_mul _ _
  · rw [hm.map_eq]
    exact hF

theorem actualPortWilsonNormalizedTransport432 (N:ℕ+)(β:ℝ)(c:TargetMatrixSU2→ℝ)
    (F G:TargetNativeGaugeField N→ℂ)
    (hF:AEStronglyMeasurable (fun U:TargetNativeGaugeField N =>
      (actualPortTargetWilsonWeight432 β c U:ℂ)*F U) (actualPortTargetGaugeMeasureLight432 N))
    (hG:AEStronglyMeasurable (fun U:TargetNativeGaugeField N =>
      (actualPortTargetWilsonWeight432 β c U:ℂ)*G U) (actualPortTargetGaugeMeasureLight432 N)):
    actualPortTargetWilsonIntegral432 N β c F / actualPortTargetWilsonIntegral432 N β c G =
      actualPortNativeWilsonIntegral432 N β c F / actualPortNativeWilsonIntegral432 N β c G := by
  rw [actualPortWilsonIntegralTransport432 N β c F hF,actualPortWilsonIntegralTransport432 N β c G hG]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Real.exp_pos _).ne')

end
end Paper
#print axioms Paper.actualPortWilsonIntegralTransport432
#print axioms Paper.actualPortWilsonNormalizedTransport432
