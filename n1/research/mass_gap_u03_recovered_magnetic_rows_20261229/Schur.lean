import Recovered.Estimate
import XuGap.ActualMagneticGraphBound

/-! Row and column sums in physical spin coordinates. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualMagneticGraphBound
variable {I : Type*} [Fintype I] {A B : Matrix I I ℂ} {a b c q : ℝ}

theorem edges_zero : edges (0 : Matrix I I ℂ) 0 := by
  simp [edges]

theorem edges_one [DecidableEq I] : edges (1 : Matrix I I ℂ) 1 := by
  simp [edges,Matrix.one_apply,apply_ite norm]

theorem edges_neg (h : edges A a) : edges (-A) a := by
  simpa only [edges,Matrix.neg_apply,norm_neg] using h

theorem edges_sub (g : edges A a) (h : edges B b) : edges (A-B) (a+b) := by
  rw [sub_eq_add_neg]
  exact edges_add g (edges_neg h)

theorem row_product (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ a) (k : ∀ i, ∑ j, ‖B i j‖ ≤ b) :
    ∀ i, ∑ j, ‖(A*B) i j‖ ≤ a*b := by
  simpa only [rowBound,one_mul] using
    row_mul (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ => by norm_num)
      A B a b ha hb (by simpa only [rowBound,one_mul] using h)
      (by simpa only [rowBound,one_mul] using k)

theorem edges_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (g : edges A a) (h : edges B b) :
    edges (A*B) (a*b) := by
  refine ⟨row_product ha hb g.1 h.1,?_⟩
  have u := row_product (A := Bᵀ) (B := Aᵀ) hb ha h.2 g.2
  rw [← Matrix.transpose_mul,mul_comm b a] at u
  exact u

#print axioms XuGap.MagneticGrid.Recovered.edges_zero
#print axioms XuGap.MagneticGrid.Recovered.edges_one
#print axioms XuGap.MagneticGrid.Recovered.edges_neg
#print axioms XuGap.MagneticGrid.Recovered.edges_sub
#print axioms XuGap.MagneticGrid.Recovered.row_product
#print axioms XuGap.MagneticGrid.Recovered.edges_mul

end XuGap.MagneticGrid.Recovered
end
