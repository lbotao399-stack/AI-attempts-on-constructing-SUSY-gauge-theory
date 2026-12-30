import SeaTranslations.Basis

/-! The overlap only needs the Wilson matrix and its positive square. No transformation rule for chirality is needed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

variable {U W : Config n}

def polarPart (X : Op n) : Op n :=
  ((1/16:ℂ) • X) *
    ∑' k : ℕ, (signCoeff k : ℂ) • (1 - (1/256:ℂ) • (star X * X))^k

theorem overlap_polar (U : Config n) :
    overlap U = (1/2:ℂ) • (1 + polarPart (wilsonX U)) := by
  have e : wilsonH U ^ 2 = star (wilsonX U) * wilsonX U := by
    rw [sq]
    exact (actualWilsonFrame U).H_square
  have c : (chir (n := n)) * chir = 1 := (actualWilsonFrame U).chirSq
  rw [overlap,polarity,slack,e,← mul_assoc,mul_smul_comm]
  have h : chir * wilsonH U = wilsonX U := by rw [wilsonH,← mul_assoc,c,one_mul]
  rw [h,polarPart]

omit [NeZero n] in
theorem polar_move (b : BasisMove n) (X : Op n) :
    b.actOp (polarPart X) = polarPart (b.actOp X) := by
  simp only [polarPart,map_mul,map_smul,b.act_tsum,b.act_power,map_sub,b.act_one,b.act_star]

theorem overlap_move (b : BasisMove n) (e : b.actOp (wilsonX U) = wilsonX W) :
    b.actOp (overlap U) = overlap W := by
  rw [overlap_polar,overlap_polar W,map_smul,map_add,b.act_one,polar_move,e]

theorem massive_move (b : BasisMove n) (e : b.actOp (wilsonX U) = wilsonX W) (m : ℝ) :
    b.actOp (massive U m) = massive W m := by
  rw [massive,map_add,map_smul,map_smul,b.act_one,overlap_move b e]
  rfl

#print axioms XuGap.SeaTranslations.polarPart
#print axioms XuGap.SeaTranslations.overlap_polar
#print axioms XuGap.SeaTranslations.polar_move
#print axioms XuGap.SeaTranslations.overlap_move
#print axioms XuGap.SeaTranslations.massive_move

end XuGap.SeaTranslations
