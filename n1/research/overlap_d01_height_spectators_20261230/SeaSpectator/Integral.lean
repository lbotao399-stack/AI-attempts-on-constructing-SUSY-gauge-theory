import SeaSpectator.Domination

/-! Normalized complex readings and a joint Borel phase. The normalizing constant is the original one. -/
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

def value (s : ActualU1ResidualStage) (f w : Family s) (q : Spectator s) : ℂ :=
  (∫ U, observed s f w q U ∂links s) / (s.Z.re : ℂ)

def maximizing (s : ActualU1ResidualStage) (f w : Family s) : Spectator s :=
  witness (support s) (chargeAt s f w)

include hs in
theorem maximum_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (maximizing s f w) :=
  witness_meas (actual_chart hs hf hw)

theorem maximum_norm (s : ActualU1ResidualStage) (f w : Family s) (p : Field s × ℝ) :
    ‖maximizing s f w p‖ = 1 := witness_norm _ _ _

include hs in
theorem maximum_point (f w : Family s) (U : Field s) :
    observed s f w (maximizing s f w) U = (densityTV s f w U : ℂ) := by
  rw [← charge_density hs]
  exact attains _ _ _

include hs in
theorem maximum_value (f w : Family s) :
    value s f w (maximizing s f w) = (readTV s f w : ℂ) := by
  have he : observed s f w (maximizing s f w) = fun U => (densityTV s f w U : ℂ) :=
    funext (maximum_point hs f w)
  rw [value,he,integral_complex_ofReal,readTV,Complex.ofReal_div]

include hs in
theorem value_bound (hf : Controlled s f A) (hw : Controlled s w B)
    {q : Spectator s} {M : ℝ} (hm : boundedOn s M q) :
    ‖value s f w q‖ ≤ M * readTV s f w := by
  have hu := stage_positive s hs
  have he := norm_integral_le_of_norm_le ((density_integrable hs hf hw).const_mul M)
    (Filter.Eventually.of_forall (point_bound hs hm f w))
  rw [integral_const_mul] at he
  rw [value,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,readTV,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hu.le

#print axioms XuGap.SeaSpectator.value
#print axioms XuGap.SeaSpectator.maximizing
#print axioms XuGap.SeaSpectator.maximum_meas
#print axioms XuGap.SeaSpectator.maximum_norm
#print axioms XuGap.SeaSpectator.maximum_point
#print axioms XuGap.SeaSpectator.maximum_value
#print axioms XuGap.SeaSpectator.value_bound

end XuGap.SeaSpectator
