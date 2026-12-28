import XuGap.TupleOverlap
import XuGap.SlotWord
import XuGap.TupleSplit

/-!
# The actual equation row and its contact vector

The transpose is bilinear. The charge transpose, order of the two
matrices, and spacing times square root of spacing are all fixed.
-/

noncomputable section
open Matrix Equiv
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n k : ℕ} [NeZero n] {β : ℝ}

theorem tupleOp_transpose (A : CBlock (FullSlot n)) :
    (tupleOp n A)ᵀ = tupleOp n Aᵀ := rfl

theorem supported_skew (U : Config n)
    (h : ActualFiniteSU2OverlapU01.gaugeDensity β U ≠ 0) (m : ℝ) :
    (ActualFiniteSU2OverlapU01.majoranaMatrix U m)ᵀ =
      -ActualFiniteSU2OverlapU01.majoranaMatrix U m := by
  obtain ⟨V,rfl⟩ := (tupleConfig_bijective n).2 U
  rw [tupleConfig_density] at h
  rw [tupleConfig_majorana V h,tupleOp_transpose,majoranaMatrix_skew,map_neg]

theorem tuple_charge_orthogonal (n : ℕ) [NeZero n] :
    (charge (n := n))ᵀ * charge = 1 := by
  have ho : (chargeForm n)ᵀ * chargeForm n = 1 := by
    rw [chargeForm_transpose,← chargeForm_star]
    exact unitary.star_mul_self_of_mem (chargeForm_unitary (n := n))
  rw [tupleSpin_charge,tupleOp_transpose,← map_mul,ho,map_one]

omit [NeZero n] in
def equationVector (a : ℝ) (f : Slot n → ℂ) : Slot n → ℂ :=
  ((a * Real.sqrt a : ℝ) : ℂ) • (charge *ᵥ f)

theorem actual_equation_vector (a m : ℝ) (U : Config n) (f : Slot n → ℂ) :
    equationRow a m U f =
      equationVector a f ᵥ* ActualFiniteSU2OverlapU01.majoranaMatrix U m := by
  rw [equationVector,ActualFiniteSU2OverlapU01.majoranaMatrix,vecMul_smul,
    ← vecMul_transpose,← vecMul_vecMul _ charge,vecMul_vecMul f,tuple_charge_orthogonal,vecMul_one]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,equationRow,vecMul,dotProduct]

theorem fieldWord_slot (U : Config n) (m : ℝ) (B : Matrix (Fin k) (Slot n) ℂ) :
    fieldWord U m k B =
    slotWord (slotOrder n) (ActualFiniteSU2OverlapU01.majoranaMatrix U m) B := rfl

theorem equation_contact (U : Config n)
    (h : ActualFiniteSU2OverlapU01.gaugeDensity β U ≠ 0) (a m : ℝ)
    (B : Matrix (Fin k) (Slot n) ℂ) (u f : Slot n → ℂ) :
    fieldWord U m (k+2) (appendedRows B u (equationRow a m U f)) =
      fieldWord U m k B * (u ⬝ᵥ equationVector a f) -
      ∑ j, (B *ᵥ equationVector a f) j * fieldWord U m k (B.updateRow j u) := by
  rw [actual_equation_vector]
  exact slotWord_shear (slotOrder n) (slotCount_pos n) _ (supported_skew U h m) B _ _

end XuGap

#print axioms XuGap.tupleOp_transpose
#print axioms XuGap.supported_skew
#print axioms XuGap.tuple_charge_orthogonal
#print axioms XuGap.actual_equation_vector
#print axioms XuGap.fieldWord_slot
#print axioms XuGap.equation_contact
