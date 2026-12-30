import SeaFrames.Roster

/-! Ordered two-row charge at one height. The sea factor stays inside the same gauge integral, with no division at zero density. -/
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
variable {g : Frames s.reference.geometry.n} {a b : ℂ} {u : Family s}

variable {n : ℕ}
theorem scaled_pair (X : Op n) (f w : Row n) (a b : ℂ) :
    pairing X (a • f) (b • w) = (a * star b) * pairing X f w := by
  rw [pairing, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, pairing]
  simp only [smul_eq_mul, mul_assoc]

include hs in
theorem rotate_charge
    (hf : ∀ U, f (gauge g U) = a • pull g (v U))
    (hw : ∀ U, w (gauge g U) = b • pull g (u U))
    {U : Field s} {c : ℝ} (hc : c ∈ spectrumRows U) :
    chargeAt s f (pairedFamily s w) (gauge g U) c =
      (a * star b) * chargeAt s v (pairedFamily s u) U c := by
  rw [charge_formula hs, charge_formula hs, invariant_sea]
  by_cases hu : sea s U = 0
  · simp [hu]
  unfold piece pairedFamily
  rw [← as_line, ← as_line, hf, hw, scaled_pair,
    ← turn_height g U hc, ← turn_center g (sea_active s hs hu),
    ← map_mul, pair_turn, mul_left_comm]

#print axioms XuGap.SeaFrames.scaled_pair
#print axioms XuGap.SeaFrames.rotate_charge

end XuGap.SeaFrames
