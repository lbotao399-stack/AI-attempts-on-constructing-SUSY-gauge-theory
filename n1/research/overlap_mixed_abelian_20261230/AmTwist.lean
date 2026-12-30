import AmAt
import GoT.Lib.Labels

/-!
# Parity conjugation on operators and its adjoints
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

def twist (T : Theory) (A : Module.End ℂ T.U.smooth) : Module.End ℂ T.U.smooth :=
  lo T (-1) * A * lo T (-1)

variable {A D : Module.End ℂ T.U.smooth}

theorem square (T : Theory) : lo T (-1) * lo T (-1) = 1 := by
  rw [← lo_mul,neg_mul_neg,one_mul,lo_one]

theorem involution (T : Theory) (A : Module.End ℂ T.U.smooth) :
    twist T (twist T A) = A := by
  simp only [twist,← mul_assoc,square,one_mul]
  rw [mul_assoc,square,mul_one]

theorem twist_mul (T : Theory) (A D : Module.End ℂ T.U.smooth) :
    twist T (A*D) = twist T A * twist T D := by
  simp only [twist,mul_assoc]
  rw [← mul_assoc (lo T (-1)) (lo T (-1)),square,one_mul]

theorem twist_adj (h : IsAdj A D) : IsAdj (twist T A) (twist T D) := by
  have a : IsAdj (lo T (-1)) (lo T (-1)) := by
    have e : (-1 : SL2)⁻¹ = -1 := by ext i j; rw [inv_neg_one]; simp
    simpa only [e] using adj_lo (T := T) (-1)
  rw [twist,twist,mul_assoc _ D]
  exact (a.mul h).mul a

#print axioms MixedVacuum.twist
#print axioms MixedVacuum.square
#print axioms MixedVacuum.involution
#print axioms MixedVacuum.twist_mul
#print axioms MixedVacuum.twist_adj
end MixedVacuum
