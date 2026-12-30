import SeaSpectator.Threshold

/-! The probes are local matrix tests while the operator is active. No choice of an ordered eigenbasis is involved. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {n : ℕ} [NeZero n]

def usable (U : Config n) (p : ℝ → ℝ) := LocalTest U (fun c => (p c : ℂ))

variable {U : Config n} {p q : ℝ → ℝ}

theorem fixed (U : Config n) (x : ℝ) : usable U (fun _ => x) := constant_test U x

theorem plus (hp : usable U p) (hq : usable U q) : usable U (fun c => p c + q c) := by
  unfold usable
  simpa only [Complex.ofReal_add] using test_add hp hq

theorem times (hp : usable U p) (hq : usable U q) : usable U (fun c => p c * q c) := by
  unfold usable
  simpa only [Complex.ofReal_mul] using test_mul hp hq

theorem minus (hp : usable U p) (hq : usable U q) : usable U (fun c => p c - q c) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using plus hp (times (fixed U (-1)) hq)

theorem ladder_test (hp : usable U p) (j : ℕ) :
    usable U (fun c => ladder (p c) j) := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    simp only [ladder,step,div_eq_mul_inv,sq]
    exact times (times ih (minus (fixed U 3) (times ih ih))) (fixed U (2:ℝ)⁻¹)

theorem probe_test {β m : ℝ} (h : Active β U m) (b : ℝ) (j : ℕ) :
    usable U (probe b j) := by
  have he : usable U (fun c => c^2) := by
    simpa [usable] using test_factor h 1 0
  have hz : usable U (seed b) := by
    unfold seed
    simp only [div_eq_mul_inv]
    exact times (minus (fixed U (b^2)) he) (fixed U (1+b^2)⁻¹)
  have hl := ladder_test hz j
  unfold probe strike
  simp only [div_eq_mul_inv]
  exact times (times hl (plus hl (fixed U 1))) (fixed U (2:ℝ)⁻¹)

#print axioms XuGap.SeaSpectator.usable
#print axioms XuGap.SeaSpectator.fixed
#print axioms XuGap.SeaSpectator.plus
#print axioms XuGap.SeaSpectator.times
#print axioms XuGap.SeaSpectator.minus
#print axioms XuGap.SeaSpectator.ladder_test
#print axioms XuGap.SeaSpectator.probe_test

end XuGap.SeaSpectator
