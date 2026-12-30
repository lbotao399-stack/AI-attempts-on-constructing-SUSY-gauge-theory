import TerminalEvents

/-!
# Only almost-everywhere control and the signed correction on each patch are needed
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
variable {n m : ℕ}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory}

variable (z : HistoryBonds t) (p : PatchTest (t.side t.depth)) (f : StepDensities t)

variable {S : MagneticScales} {b : Micro S} {y : Column b} {eq : t.side 0 = b.side}

theorem HistoryBonds.patch_floor (a : f.starts y eq) (side : t.side t.depth = m)
    (V : Config m) (r c : ℝ)
    (l : ∀ᵐ U ∂(linkMeasure m).restrict (patch V r), c ≤ f.lastValue side U) :
    (linkMeasure m).real (patch V r) * c -
      z.correction f side (patch V r) (patch_measurable _ _) ≤ y.compensated := by
  have g := setIntegral_mono_ae_restrict (μ:=linkMeasure m) (f:=fun _ => c)
    (integrable_const c).integrableOn
    (changeGrid_integrable side.symm (f.int _ _)).integrableOn l
  rw [setIntegral_const,smul_eq_mul] at g
  exact (sub_le_sub_right g _).trans (z.recover f a side _ (patch_measurable V r))

def HistoryBonds.patchLoss (z : HistoryBonds t) (f : StepDensities t)
    (side : t.side t.depth = m) (V : Config m) (r : ℝ) :=
  z.correction f side (patch V r) (patch_measurable _ _)

theorem HistoryBonds.quotient_test (g : StepDensities t) (a : f.starts b.vac eq)
    (K : ℕ) (c : g.starts (b.pair K) eq) (side : t.side t.depth = S.n)
    (q : 0 < b.vac.compensated) (x : ℝ) :
    x ≤ b.quotient K ↔
      x * (∫ V, f.lastValue side V ∂linkMeasure S.n) + z.loss (PatchTest.full _) g ≤
      (∫ V, g.lastValue side V ∂linkMeasure S.n) + x * z.loss (PatchTest.full _) f := by
  rw [← micro_quotient,le_div_iff₀ q,←z.uncut f a side,←z.uncut g c side,mul_sub]
  constructor <;> intro h <;> linarith only [h]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.patch_floor
#print axioms XuGap.MagneticGrid.HistoryBonds.quotient_test
