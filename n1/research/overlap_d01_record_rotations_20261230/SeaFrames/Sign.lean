import SeaFrames.Rotation

/-! A separating twist reverses the entire off-diagonal charge. The assertion holds at every marked point after extending by zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {i j t : Label s.reference.geometry.n}

def atom (s : ActualU1ResidualStage) (f w : Family s) : Spectator s :=
  coefficient (SeaSpectator.support s) (chargeAt s f (pairedFamily s w))

include hs in
theorem signed_atom (hf : Rooted i f) (hw : Rooted j w)
    (hi : tone t i = -1) (hj : tone t j = 1) (p : Field s × ℝ) :
    atom s f w (shiftPoint (twist t) p) = -atom s f w p := by
  rcases p with ⟨U,c⟩
  simp only [atom, coefficient, SeaSpectator.support, shiftPoint, same_heights]
  split_ifs with h
  · rw [rotate_charge hs (hf t) (hw t) h, hi, hj, star_one, mul_one, neg_one_mul]
  · simp

include hs in
theorem signed_value (hf : Rooted i f) (hw : Rooted j w)
    (hi : tone t i = -1) (hj : tone t j = 1) (q : Spectator s) :
    value s f (pairedFamily s w) q =
      -value s f (pairedFamily s w) (q ∘ shiftPoint (twist t)) := by
  simpa only [hi, hj, star_one, mul_one, neg_one_mul] using rotate_value hs (hf t) (hw t) q

include hs in
theorem fixed_zero (hf : Rooted i f) (hw : Rooted j w)
    (hi : tone t i = -1) (hj : tone t j = 1) {q : Spectator s}
    (hq : q ∘ shiftPoint (twist t) = q) : value s f (pairedFamily s w) q = 0 := by
  have e := signed_value hs hf hw hi hj q
  rw [hq] at e
  linear_combination (1/2 : ℂ) * e

#print axioms XuGap.SeaFrames.atom
#print axioms XuGap.SeaFrames.signed_atom
#print axioms XuGap.SeaFrames.signed_value
#print axioms XuGap.SeaFrames.fixed_zero

end XuGap.SeaFrames
