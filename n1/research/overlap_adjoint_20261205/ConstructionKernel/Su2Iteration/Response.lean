import Su2Iteration.Variation
import Su2Iteration.Compose

/-! A derivative hitting a retained source acts on its true transported mean. Wick contacts are constants in the fine fermion variables. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra
variable (M : Matrix (Slot n) (Slot l) ℂ) (c : ℂ)

theorem delete_map (d : Module.Dual ℂ (Test (Slot l))) (p : Bra (Slot n)) :
    contractLeft d (ExteriorAlgebra.map M.vecMulLinear p) =
      ExteriorAlgebra.map M.vecMulLinear (contractLeft (d.comp M.vecMulLinear) p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap z => rw [AlgHom.commutes,contractLeft_algebraMap,contractLeft_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a u ha =>
    rw [map_mul (ExteriorAlgebra.map M.vecMulLinear),
      show ExteriorAlgebra.map M.vecMulLinear (ι _ u) = ι _ (u ᵥ* M)
        from ExteriorAlgebra.map_apply_ι _ _,contractLeft_ι_mul,ha,contractLeft_ι_mul,
      map_sub,map_smul,map_mul (ExteriorAlgebra.map M.vecMulLinear),
      show ExteriorAlgebra.map M.vecMulLinear (ι _ u) = ι _ (u ᵥ* M)
        from ExteriorAlgebra.map_apply_ι _ _]
    rfl

theorem delete_pull (d : Module.Dual ℂ (Test (Slot l))) (p : Bra (Slot n)) :
    contractLeft d (pull M c p) = pull M c (contractLeft (d.comp M.vecMulLinear) p) := by
  rw [pull_apply,pull_apply,delete_map]
  exact congrArg (ExteriorAlgebra.map M.vecMulLinear)
    (changeForm_contractLeft (contact_alternating n (-c)) _ _).symm

theorem delete_pull_slot (k : Slot l) (p : Bra (Slot n)) :
    contractLeft (coordinate k) (pull M c p) =
      ∑ i, M i k • pull M c (contractLeft (coordinate i) p) := by
  have he : (coordinate k).comp M.vecMulLinear = ∑ i, M i k • coordinate i := by
    apply LinearMap.ext
    intro u
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,Matrix.vecMulLinear_apply]
    change (u ᵥ* M) k = ∑ i, M i k * u i
    simp [Matrix.vecMul,dotProduct,mul_comm]
  rw [delete_pull,he,map_sum,LinearMap.sum_apply,map_sum]
  simp only [map_smul,LinearMap.smul_apply]

def response (N : Matrix (Slot n) (Slot l) ℂ) (p : Bra (Slot n)) : Bra (Slot l) :=
  ∑ i, gen (N i) * pull M c (contractLeft (coordinate i) p)

theorem variation_pull (Q : Op l) (p : Bra (Slot n)) :
    variation Q (pull M c p) = response M c (M*Q) p := by
  simp only [variation,delete_pull_slot,Finset.mul_sum]
  rw [Finset.sum_comm,response]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (M*Q) i = M i ᵥ* Q from rfl,← gen_rows,Finset.sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc]

end XuGap.Su2Construction.Block
end
