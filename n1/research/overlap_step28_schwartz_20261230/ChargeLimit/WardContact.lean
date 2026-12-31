import ChargeLimit.WardSum
import ChargeLimit.WardProduct

/-! The full normalized expectation of a varied word. No pair of
sites is assumed distinct. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
open Physical (sign parity)

def contact (β : ℝ) (c : SU2 → ℝ) (α : Fin 4) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (i : Fin k) :=
  suffix l i * expectation β c (marked β α Z l x i)

theorem contact_sum (hz : Graded Z) (β : ℝ) (hc : IsCutoff c) (p : Lattice N)
    (α : Fin 4) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    expectation β c (variation β p α (letters Z l x)) =
      ∑ i, if p = x i then contact β c α Z l x i else 0 := by
  rw [show variation β p α (letters Z l x) =
    (fun U => ∑ i, hit p l x i • marked β α Z l x i U) from funext (product hz β p α l x)]
  rw [expect_combo (F:=marked β α Z l x)
    (fun i => readable β hc (marked_tame _ _ _ _ _ i))]
  simp [hit,contact,ite_mul]

theorem profile_contacts (hz : Graded Z) (β : ℝ) (hc : IsCutoff c)
    (α : Fin 4) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) (f : Lattice N → ℂ) :
    (∑ p, f p * expectation β c (variation β p α (letters Z l x))) =
      ∑ i, f (x i) * contact β c α Z l x i := by
  simp only [contact_sum hz β hc,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

end ChargeLimit.LatticeWard
