import XuGap.PairedFrame
import XuGap.PairPencil

/-!
# Linear symmetries of the sign interpolation

The D path only preserves the alternating and quaternionic relations.
The stronger overlap relation is needed solely for the last leg.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n] {D Z : Op n}

def pairShape (D : Op n) : Prop :=
  respectsJ (originalJ n) D ∧ (charge * D)ᵀ = -(charge * D)

theorem pairShape_one (n : ℕ) [NeZero n] : pairShape (1 : Op n) :=
  ⟨respectsJ.one _, by rw [mul_one,original_charge_skew]⟩

theorem pairShape.add (hd : pairShape D) (hz : pairShape Z) : pairShape (D+Z) :=
  ⟨hd.1.add hz.1, by rw [mul_add,transpose_add,hd.2,hz.2,neg_add]⟩

theorem pairShape.scale (hd : pairShape D) (t : ℝ) : pairShape (t • D) :=
  ⟨hd.1.scale t, by rw [Algebra.mul_smul_comm,transpose_smul,hd.2,smul_neg]⟩

theorem pairShape_zero (n : ℕ) [NeZero n] : pairShape (0 : Op n) := by
  simpa only [zero_smul] using (pairShape_one n).scale 0

theorem pairShape.skew (hd : pairShape D) (hz : pairShape Z) :
    (pairPencil charge D Z)ᵀ = -pairPencil charge D Z :=
  pairPencil_skew (original_charge_skew n) hd.2 hz.2

theorem original_pairShape {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}
    (h : originalActive r U) : pairShape (r.actualD U) :=
  ⟨originalJ_respects h, actualU1Form_skew r U h⟩

end XuGap

#print axioms XuGap.pairShape_one
#print axioms XuGap.pairShape.add
#print axioms XuGap.pairShape.scale
#print axioms XuGap.pairShape_zero
#print axioms XuGap.pairShape.skew
#print axioms XuGap.original_pairShape
