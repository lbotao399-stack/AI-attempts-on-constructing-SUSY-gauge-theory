import Su2Construction.TorusMove
import Su2Construction.TestData

/-! The complete site-spin-colour row and its actual translation. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

namespace Torus.Move
variable {n : ℕ} [NeZero n] (τ : Torus.Move n)

def matrix : Op n := fun i j => if j = τ.slot i then τ.sgn i.1 else 0

def row : Test (Slot n) →ₗ[ℂ] Test (Slot n) := Matrix.vecMulLinear τ.matrix

theorem row_at (v : Test (Slot n)) (i : Slot n) :
    τ.row v (τ.slot i) = v i * τ.sgn i.1 := by
  change (v ᵥ* τ.matrix) (τ.slot i) = _
  simp only [Matrix.vecMul,dotProduct,matrix,Equiv.apply_eq_iff_eq,mul_ite,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem row_read (v : Test (Slot n)) (i : Slot n) :
    τ.row v i = v (τ.slot.symm i) * τ.sgn (τ.slot.symm i).1 := by
  simpa only [Equiv.apply_symm_apply] using τ.row_at v (τ.slot.symm i)

theorem row_length (v : Test (Slot n)) : len (τ.row v) = len v := by
  have e : len (τ.row v) ^ 2 = len v ^ 2 := by
    rw [len_sq,len_sq,← Equiv.sum_comp τ.slot (fun i => ‖τ.row v i‖^2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [τ.row_at,norm_mul,mul_pow,sq ‖τ.sgn _‖,← norm_mul,τ.sgn_sq,norm_one,mul_one]
  nlinarith [len_nonneg v,len_nonneg (τ.row v)]

theorem continuous_cfg : Continuous τ.cfg :=
  continuous_pi fun l => continuous_apply (τ.site l.1,l.2)

theorem continuous_row : Continuous τ.row :=
  continuous_id.matrix_vecMul continuous_const

end Torus.Move
end XuGap.Su2Construction
end
