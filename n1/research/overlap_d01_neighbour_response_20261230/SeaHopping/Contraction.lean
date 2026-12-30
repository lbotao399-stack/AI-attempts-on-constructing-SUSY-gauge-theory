import SeaHopping.Pin

/-! The full colour contraction is a gauge invariant density at each admitted singular height. This property holds before the link integral. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable (x : Site s.reference.geometry.n) (μ l : Fin 4)

def colourAtom (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (μ l : Fin 4)
    (U : Field s) (c : ℝ) : ℂ :=
  ∑ a : Fin 3, chargeAt s (walkRow μ (x,l,a)) (pairedFamily s (readRow s (x,l,a))) U c

include hs in
theorem atom_trace (U : Field s) (c : ℝ) :
    colourAtom s x μ l U c = -(sea s U : ℂ) * Matrix.trace
      (pin x l * (forward U μ * (heightProjection U c * center U s.mass))) := by
  rw [colourAtom,local_trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [charge_formula hs,pairedFamily,readRow,piece,← as_line,← forward_row,read_pair]

include hs in
theorem invariant_atom (g : Frames s.reference.geometry.n) (U : Field s)
    {c : ℝ} (hc : c ∈ spectrumRows U) :
    colourAtom s x μ l (gauge g U) c = colourAtom s x μ l U c := by
  rw [atom_trace hs,atom_trace hs,invariant_sea]
  by_cases h : sea s U = 0
  · simp [h]
  rw [← forward_turn,← turn_height g U hc,← turn_center g (sea_active s hs h),
    ← map_mul,← map_mul]
  have e (A : Op s.reference.geometry.n) :
      Matrix.trace (pin x l * turn g A) = Matrix.trace (pin x l * A) := by
    conv_lhs => rw [← turn_pin x l g,← map_mul]
    change Matrix.trace (frame g * (pin x l * A) * star (frame g)) = _
    rw [Matrix.trace_mul_comm _ (star (frame g)),← mul_assoc,cancel_left,one_mul]
  rw [e]

#print axioms XuGap.SeaHopping.colourAtom
#print axioms XuGap.SeaHopping.atom_trace
#print axioms XuGap.SeaHopping.invariant_atom

end XuGap.SeaHopping
