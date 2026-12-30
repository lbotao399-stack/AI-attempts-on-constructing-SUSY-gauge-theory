import SeaSpectator.Rotation

/-! Every second-moment estimate and the converse retain the original coefficient and the unmodified vacuum divisor. -/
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

variable {p : ℝ}

include hs in
theorem signed_iff (hf : Controlled s f A) (hw : Controlled s w B) :
    s.mass * readTV s f w ^ 2 ≤ p ↔
      ∀ q : Spectator s, Measurable q → boundedOn s 1 q →
        s.mass * ‖value s f w q‖ ^ 2 ≤ p := by
  constructor
  · intro h q hq hb
    have he := (dual_iff hs hf hw _).mp le_rfl q hq hb
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
      (residual_mass_pos s hs).le).trans h
  · intro h
    obtain ⟨q,hq,hb,_,he⟩ := (greatest hs hf hw).1
    rw [he]
    exact h q hq hb

include hs in
theorem signed_observation (hf : Controlled s f A) (hw : Controlled s w B)
    (q : Spectator s) (hq : Measurable q) (hb : boundedOn s 1 q) :
    Integrable (observed s f w q) (links s) ∧
      s.mass * ‖value s f w q‖ ^ 2 ≤ -(physical s f f).re * second s w :=
  ⟨observed_integrable hs hf hw hq hb,
    (signed_iff hs hf hw).mp (signed_second hs hf hw) q hq hb⟩

#print axioms XuGap.SeaSpectator.signed_iff
#print axioms XuGap.SeaSpectator.signed_observation

end XuGap.SeaSpectator
