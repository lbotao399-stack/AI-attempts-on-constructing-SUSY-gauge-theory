import SeaSpectator.Integral

/-! Norm duality with an actual maximizer, together with an integral estimate for every admissible spectator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

def rangeOf (s : ActualU1ResidualStage) (f w : Family s) : Set ℝ :=
  {t | ∃ q : Spectator s, Measurable q ∧ boundedOn s 1 q ∧
    Integrable (observed s f w q) (links s) ∧ t = ‖value s f w q‖}

include hs in
theorem tv_pos (f w : Family s) : 0 ≤ readTV s f w := by
  apply div_nonneg _ (stage_positive s hs).le
  apply integral_nonneg
  intro U
  rw [← charge_density hs]
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem optimal_admissible (s : ActualU1ResidualStage) (f w : Family s) :
    boundedOn s 1 (maximizing s f w) :=
  fun U _ c _ => (maximum_norm s f w (U,c)).le

include hs in
theorem greatest (hf : Controlled s f A) (hw : Controlled s w B) :
    IsGreatest (rangeOf s f w) (readTV s f w) := by
  constructor
  · have hm := maximum_meas hs hf.meas hw.meas
    have hb := optimal_admissible s f w
    refine ⟨maximizing s f w,hm,hb,observed_integrable hs hf hw hm hb,?_⟩
    rw [maximum_value hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tv_pos hs _ _)]
  · rintro t ⟨q,_,hb,_,rfl⟩
    simpa only [one_mul] using value_bound hs hf hw hb

include hs in
theorem dual_iff (hf : Controlled s f A) (hw : Controlled s w B) (C : ℝ) :
    readTV s f w ≤ C ↔
      ∀ q : Spectator s, Measurable q → boundedOn s 1 q → ‖value s f w q‖ ≤ C := by
  constructor
  · intro h q hq hm
    exact ((greatest hs hf hw).2
      ⟨q,hq,hm,observed_integrable hs hf hw hq hm,rfl⟩).trans h
  · intro h
    obtain ⟨q,hq,hm,_,he⟩ := (greatest hs hf hw).1
    exact he.symm ▸ h q hq hm

#print axioms XuGap.SeaSpectator.rangeOf
#print axioms XuGap.SeaSpectator.tv_pos
#print axioms XuGap.SeaSpectator.optimal_admissible
#print axioms XuGap.SeaSpectator.greatest
#print axioms XuGap.SeaSpectator.dual_iff

end XuGap.SeaSpectator
