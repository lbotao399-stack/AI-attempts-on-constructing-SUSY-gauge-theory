import SeaSpectator.Diagonal

/-! The coefficients are the original ordered two-row words with the gauge factor. The vacuum and the minus sign are retained. -/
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

open ActualU2GaugeMass

def support (s : ActualU1ResidualStage) (U : Field s) : Finset ℝ := spectrumRows U

def chargeAt (s : ActualU1ResidualStage) (f w : Family s) (U : Field s) (c : ℝ) : ℂ :=
  (gaugeDensity s.reference.beta U : ℂ) * sliced U s.mass (f U) (w U) c

include hs in
theorem charge_formula (f w : Family s) (U : Field s) (c : ℝ) :
    chargeAt s f w U c =
      -(sea s U : ℂ) * piece U (center U s.mass) (f U) (w U) c := by
  unfold chargeAt
  by_cases he : gaugeDensity s.reference.beta U = 0
  · simp [he,sea]
  rw [actual_slice (stage_active s hs he),actual_sea]
  ring

include hs in
theorem charge_density (f w : Family s) (U : Field s) :
    ∑ c ∈ support s U, ‖chargeAt s f w U c‖ = densityTV s f w U := by
  rw [density_eq hs]
  unfold variation support
  simp only [charge_formula hs,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sea_nonneg s hs U),Finset.mul_sum]

include hs in
theorem evaluated (f w : Family s) (U : Field s) {p : ℝ → ℝ}
    {A : Op s.reference.geometry.n} (hm : Multiplier U A (fun c => (p c : ℂ))) :
    packet (support s) (chargeAt s f w) (fun t => (p t.2 : ℂ)) U =
      -(sea s U : ℂ) * line (A * center U s.mass) (f U) (w U) := by
  rw [evaluate hm,Finset.mul_sum]
  unfold packet support
  apply Finset.sum_congr rfl
  intro c _
  rw [charge_formula hs]
  ring

#print axioms XuGap.SeaSpectator.support
#print axioms XuGap.SeaSpectator.chargeAt
#print axioms XuGap.SeaSpectator.charge_formula
#print axioms XuGap.SeaSpectator.charge_density
#print axioms XuGap.SeaSpectator.evaluated

end XuGap.SeaSpectator
