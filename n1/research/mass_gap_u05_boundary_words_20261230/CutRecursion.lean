import BoundaryWords.Cuts

/-! Moving the left contraction across a letter and moving it to the far end of a monomial. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}

theorem front_cons (f : Slot n → ℂ) (i : Slot n) (w : List (Slot n)) :
    leftCut f (mon (i::w)) = f i • mon w - FreeAlgebra.ι ℂ i * leftCut f (mon w) := by
  rw [front_mon,front_mon,removeLetter,removeLetter]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.getElem_fin,Fin.val_zero,pow_zero,one_mul,List.getElem_cons_zero,List.eraseIdx_cons_zero,
    Fin.val_succ,List.getElem_cons_succ,List.eraseIdx_cons_succ,mon_cons,pow_succ,mul_neg,
    mul_one,neg_mul,neg_smul,Finset.sum_neg_distrib,Finset.mul_sum,mul_smul_comm,sub_eq_add_neg]

theorem front_left (f : Slot n → ℂ) (i : Slot n) (X : Obs n) :
    leftCut f (FreeAlgebra.ι ℂ i * X) = f i • X - FreeAlgebra.ι ℂ i * leftCut f X := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [← mon_cons,front_cons]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add,map_add,hx,hy,smul_add]
    abel
  | smul c x _ hx => simp only [mul_smul_comm,map_smul,hx,smul_sub,smul_comm (f i) c]

theorem front_last (f : Slot n → ℂ) (i : Slot n) (w : List (Slot n)) :
    leftCut f (mon w * FreeAlgebra.ι ℂ i) = leftCut f (mon w) * FreeAlgebra.ι ℂ i +
      ((-1:ℂ)^w.length * f i) • mon w := by
  induction w with
  | nil =>
    have h : leftCut f 1 = 0 := by rw [← mon_nil,front_mon]; simp [removeLetter]
    simpa [h,mon_nil] using (front_left f i 1)
  | cons j w ih =>
    rw [mon_cons,mul_assoc,front_left,ih,front_left,sub_mul,smul_mul_assoc,
      mul_assoc,List.length_cons,pow_succ,mul_neg_one,neg_mul,neg_smul,mul_add,mul_smul_comm]
    abel

#print axioms BoundaryWords.front_cons
#print axioms BoundaryWords.front_left
#print axioms BoundaryWords.front_last

end BoundaryWords
end
