import ChargeLimit.AnchorQuadratic

/-! Finite words produce mixed quadratic forms even for a list without Hermiticity or positivity. The right action transposes the coefficient matrix. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable (K : MatrixEntry) (u v w : Formal) (t : ℂ)

lemma sum_left : gram K (u+v) w = gram K u w + gram K v w := by
  unfold gram
  rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]

lemma smul_left : gram K (t • u) v = star t * gram K u v := by
  unfold gram
  rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]

lemma sum_right : gram K u (v+w) = gram K u v + gram K u w := by
  rw [gram,gram,gram,← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_add_index'] <;> simp [mul_add,add_mul]

lemma smul_right : gram K u (t • v) = t * gram K u v := by
  rw [gram,gram,Finsupp.mul_sum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_smul_index]
  · rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun b _ => ?_
    ring
  simp

def form (v : Fin 3 → Formal) (x : Fit) := ∑ i, x i • v i

lemma expansion (v : Fin 3 → Formal) (x : Fit) :
    gram K (form v x) (form v x) = bil (fun i j => gram K (v i) (v j)) x x := by
  simp only [form,bil,Fin.sum_univ_three,sum_left,sum_right,smul_left,smul_right]
  ring

theorem quadratic_gram (v : Fin 3 → Formal) :
    Quadratic (fun x => gram K (form v x) (form v x)) := by
  refine ⟨0,fun i j => gram K (v i) (v j),funext fun x => ?_⟩
  rw [quad,zero_add,expansion]

theorem quadratic_star (v : Fin 3 → Formal) :
    Quadratic (fun x => gram K (form v (star x)) (form v (star x))) := by
  refine ⟨0,fun i j => gram K (v j) (v i),funext fun x => ?_⟩
  rw [quad,zero_add,expansion]
  simp only [bil,Pi.star_apply,star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end ChargeLimit.Stability
