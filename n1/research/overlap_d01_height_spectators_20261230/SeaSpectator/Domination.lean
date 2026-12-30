import SeaSpectator.Observe

/-! A pointwise bound for any height test. Spectator control is used only on the active support. -/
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

abbrev Spectator (s : ActualU1ResidualStage) := Field s × ℝ → ℂ

def boundedOn (s : ActualU1ResidualStage) (M : ℝ) (q : Spectator s) : Prop :=
  ∀ U : Field s, Active s.reference.beta U s.mass → ∀ c ∈ support s U, ‖q (U,c)‖ ≤ M

def observed (s : ActualU1ResidualStage) (f w : Family s) (q : Spectator s) :=
  packet (support s) (chargeAt s f w) q

include hs in
theorem observed_meas (hf : Measurable f) (hw : Measurable w)
    {q : Spectator s} (hq : Measurable q) : Measurable (observed s f w q) :=
  joint (actual_chart hs hf hw) hq

include hs in
theorem atom_active {U : Field s} {c : ℝ} (hne : chargeAt s f w U c ≠ 0) :
    Active s.reference.beta U s.mass := by
  apply sea_active s hs
  intro hz
  exact hne (by simp [charge_formula hs,hz])

include hs in
theorem point_bound {q : Spectator s} {M : ℝ} (hm : boundedOn s M q)
    (f w : Family s) (U : Field s) :
    ‖observed s f w q U‖ ≤ M * densityTV s f w U := by
  rw [← charge_density hs,Finset.mul_sum]
  unfold observed packet
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [norm_mul]
  by_cases he : chargeAt s f w U c = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (hm U (atom_active hs he) c hc) (norm_nonneg _)

include hs in
theorem observed_integrable (hf : Controlled s f A) (hw : Controlled s w B)
    {q : Spectator s} (hq : Measurable q) {M : ℝ} (hm : boundedOn s M q) :
    Integrable (observed s f w q) (links s) :=
  ((density_integrable hs hf hw).const_mul M).mono'
    (observed_meas hs hf.meas hw.meas hq).aestronglyMeasurable
    (Filter.Eventually.of_forall (point_bound hs hm f w))

#print axioms XuGap.SeaSpectator.Spectator
#print axioms XuGap.SeaSpectator.boundedOn
#print axioms XuGap.SeaSpectator.observed
#print axioms XuGap.SeaSpectator.observed_meas
#print axioms XuGap.SeaSpectator.atom_active
#print axioms XuGap.SeaSpectator.point_bound
#print axioms XuGap.SeaSpectator.observed_integrable

end XuGap.SeaSpectator
