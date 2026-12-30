import SeaTranslations.Basis

/-! A row supported at one input coordinate carries the corresponding diagonal entry exactly, with no seam or spin phase. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

def At (b : BasisMove n) (j k : Slot n) : Prop :=
  ∀ i, i ≠ k → b.V j i = 0

theorem isolate {b : BasisMove n} {j k : Slot n} (e : At b j k) (X : Op n) :
    b.actOp X j j = b.V j k * X k k * star (b.V j k) := by
  change (b.V * X * star b.V) j j = _
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [Matrix.mul_apply,Finset.sum_eq_single k]
    · rfl
    · intro i _ hi
      rw [e i hi,zero_mul]
    · simp
  · intro i _ hi
    rw [Matrix.star_apply,e i hi,star_zero,mul_zero]
  · simp

theorem move_diagonal {b : BasisMove n} {j k : Slot n} (e : At b j k) (X : Op n) :
    b.actOp X j j = X k k := by
  have u := isolate e 1
  rw [b.act_one,Matrix.one_apply_eq,Matrix.one_apply_eq,mul_one] at u
  rw [isolate e,mul_right_comm,← u,one_mul]

#print axioms XuGap.SeaTranslations.At
#print axioms XuGap.SeaTranslations.isolate
#print axioms XuGap.SeaTranslations.move_diagonal

end XuGap.SeaTranslations
