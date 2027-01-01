import ChargeLimit.APColor

/-! Insertion of a site color matrix, before the signed free shift. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

abbrev Sites (N : ℕ+) := Lattice N → ℝ

def paint (f : Lattice N → Color) : FieldOp N :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then f p.1 p.2.2 q.2.2 else 0

def dye (f : Lattice N → ℂ) (M : Color) : FieldOp N :=
  paint fun x => f x • M

lemma paint_one (N : ℕ+) : paint (N:=N) (fun _ => 1) = 1 := by
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  simp [paint,Matrix.one_apply,← ite_and,and_assoc]

lemma painted (f : Lattice N → Color) (B : FieldOp N) (p q : Component N) :
    (paint f * B) p q = ∑ b, f p.1 p.2.2 b * B (p.1,p.2.1,b) q := by
  simp only [Matrix.mul_apply,paint,of_apply,Fintype.sum_prod_type,ite_and,
    ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

abbrev T (cut : Lattice N) (i : Fin 4) := hopping cut (1:GaugeField N) i

lemma shift (cut : Lattice N) (U : GaugeField N) (i : Fin 4) :
    hopping cut U i = paint (fun x => Paper.adjoint (U (x,i))) * T cut i := by
  ext p q
  rw [painted]
  simp only [T,hopping,Matrix.of_apply,Pi.one_apply,adjoint_one,Matrix.one_apply]
  by_cases h : p.1 + unitStep i = q.1
  · simp only [h,if_true]
    rw [Finset.sum_eq_single q.2.2]
    · rw [if_pos rfl]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  · simp [h]

end ChargeLimit.Screening
