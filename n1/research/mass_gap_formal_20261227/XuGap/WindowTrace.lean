import XuGap.WindowRead
import XuGap.ProjectedSites

/-!
# Window mass is half the total square read over an orthonormal frame
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}
    {E : Matrix (FullSlot n) FourModes ℂ}

def modeVector (E : Matrix (FullSlot n) FourModes ℂ) (j : FourModes) : SpinSpace (FullSlot n) :=
  (EuclideanSpace.equiv _ ℂ).symm fun i => E i j

theorem modeFrame.unit_sq (e : modeFrame D E) (j : FourModes) :
    ‖modeVector E j‖^2 = 1 := by
  have he : (Eᴴ * E) j j = 1 := by rw [e.gram, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at he
  have hx := congrArg Complex.re he
  rw [Complex.re_sum,Complex.one_re] at hx
  rw [PiLp.norm_sq_eq_of_L2]
  refine Eq.trans (sum_congr rfl ?_) hx
  intro i _
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  rfl

theorem plusKernel.frame_entry (k : plusKernel D K) (e : modeFrame D E) (i : FullSlot n) :
    ∑ j, ‖modeVector E j i‖^2 = (K i i).re := by
  rw [k.frame_eq e,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  rfl

theorem plusKernel.window_trace (k : plusKernel D K) (h : chargedOverlap D)
    (e : modeFrame D E) (B : Finset (BoxSite n)) :
    ∑ j, ‖windowRead B (modeVector E j)‖^2 = 2 * ∑ x ∈ B, siteMass K x := by
  simp only [windowRead_norm]
  rw [sum_comm]
  simp only [k.frame_entry e, Fintype.sum_prod_type, siteMass, mul_sum]
  rw [← sum_coe_sort B]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  let p := plusLabel x.val a
  change (∑ i, (lineBlock K p p i i).re) = 2 * lineMass K p
  rw [Fin.sum_univ_two, k.diagonal h]
  simp [two_mul]

end XuGap

#print axioms XuGap.modeFrame.unit_sq
#print axioms XuGap.plusKernel.frame_entry
#print axioms XuGap.plusKernel.window_trace
