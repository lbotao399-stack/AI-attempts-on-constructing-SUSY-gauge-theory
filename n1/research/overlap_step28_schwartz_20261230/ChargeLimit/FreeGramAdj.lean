import ChargeLimit.FreeGramReference

/-! The reflected first row is dictated by Majorana conjugation. On the second row the clock cancels. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

def adj (K : Table) : Table := Matrix.of fun a b =>
  ∑ c : Fin 4, conjugation (label a) (label (a.1,c)) *
    (K (a.1,c) b / (clock a.1 * clock b.1))

def mirrorRow (v : Spin) (a : Cube.Input) : ℂ :=
  ∑ α : Fin 4, star (vector v (a.1,α)) *
    conjugation (label (a.1,α)) (label a) / clock a.1

def test (K : Table) (v w : Spin) :=
  ∑ a, ∑ b, mirrorRow v a * word w b * K a b

lemma adj_row (K : Table) (v w : Spin) (d : Cube.Pair) (b : Cube.Input) :
    (∑ α : Fin 4, star (vector v (d,α)) * adj K (d,α) b * vector w b) =
      ∑ c : Fin 4, mirrorRow v (d,c) * word w b * K (d,c) b := by
  simp only [adj,Matrix.of_apply,mirrorRow,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show vector w b = clock b.1 * word w b from rfl]
  have hn := clock_ne b.1
  field_simp

theorem adj_form (K : Table) (v : Spin) :
    form (adj K) (vector v) = test K v v := by
  rw [form_eq,test,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Fin 4))
    (f:=fun c b => mirrorRow v (d,c) * word v b * K (d,c) b)]
  exact Finset.sum_congr rfl fun b _ => adj_row K v v d b

lemma adj_scale (K : Table) (z : ℂ) (a b : Cube.Input) :
    adj (z • K) a b = z * adj K a b := by
  simp only [adj,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma test_scale (K : Table) (z : ℂ) (v w : Spin) :
    test (z • K) v w = z * test K v w := by
  simp only [test,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ChargeLimit.FreeGram
