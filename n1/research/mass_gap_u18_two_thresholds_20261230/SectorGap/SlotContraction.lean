import SectorGap.WordContraction

/-!
# The creation operator for the given ordering prescription

Multiplication by a slot after ordering pulls back to left
multiplication plus its graded contraction before ordering. Linearity
gives the rule for rows of arbitrary covariant differences.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered LatticeDag.Exchange
open scoped Matrix
namespace SectorGap.LocalOrder.Wick

variable {n : ℕ} [NeZero n]

def annihilate (i : Slot n) : Obs n →ₗ[ℂ] Obs n :=
  remove (contact i) (fun _ => -1)

theorem positions (i : Slot n) (l : List (Slot n)) :
    annihilate i (mon l) =
      ∑ j : Fin l.length, ((-1)^j.val * contact i l[j]) • mon (l.eraseIdx j) := by
  induction l with
  | nil => simp [annihilate,mon_nil,remove_one]
  | cons x l ih =>
    rw [mon_cons,annihilate,remove_cons,← annihilate,ih]
    simp [Fin.sum_univ_succ,Finset.mul_sum,mul_smul_comm,mon_cons,pow_succ,
      ← Finset.sum_neg_distrib]

theorem order_slot (i : Slot n) (P : Obs n) :
    order (FreeAlgebra.ι ℂ i * P + annihilate i P) =
      FreeAlgebra.ι ℂ i * order P := by
  induction spanning P using Submodule.span_induction with
  | mem A h =>
    obtain ⟨l,rfl⟩ := h
    change order (FreeAlgebra.ι ℂ i * mon l + annihilate i (mon l)) =
      FreeAlgebra.ι ℂ i * order (mon l)
    rw [← mon_cons,positions,map_add,monomial,monomial,orderWord]
    simp only [map_sum,map_smul,monomial,sub_add_cancel]
  | zero => simp
  | add A B _ _ ha hb =>
    simp only [mul_add,map_add] at ha hb ⊢
    rw [← ha,← hb]
    abel
  | smul c A _ ha =>
    simp only [map_smul,mul_smul_comm,← smul_add,ha]

def hit (f : Slot n → ℂ) : Obs n →ₗ[ℂ] Obs n :=
  ∑ i, f i • annihilate i

theorem order_row (f : Slot n → ℂ) (P : Obs n) :
    order (row f * P + hit f P) = row f * order P := by
  simp only [row,hit,Finset.sum_mul,smul_mul_assoc,LinearMap.sum_apply,LinearMap.smul_apply,
    ← Finset.sum_add_distrib,← smul_add,map_sum,map_smul,order_slot]

omit [NeZero n] in
theorem hit_one (f : Slot n → ℂ) : hit f 1 = 0 := by
  simp [hit,annihilate,remove_one]

omit [NeZero n] in
theorem hit_slot (f : Slot n → ℂ) (j : Slot n) (P : Obs n) :
    hit f (FreeAlgebra.ι ℂ j * P) =
      (∑ i, f i * contact i j) • P - FreeAlgebra.ι ℂ j * hit f P := by
  simp only [hit,LinearMap.sum_apply,LinearMap.smul_apply,annihilate,remove_cons,
    neg_one_smul,smul_add,smul_neg,smul_smul,Finset.sum_add_distrib,
    ← Finset.sum_smul,Finset.sum_neg_distrib,Finset.mul_sum,mul_smul_comm,sub_eq_add_neg]

omit [NeZero n] in
theorem hit_row (F G : Op n) (i j : Slot n) (P : Obs n) :
    hit (F i) (row (G j) * P) =
      (F * (contact (n := n)) * Gᵀ) i j • P - row (G j) * hit (F i) P := by
  simp only [row,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,hit_slot,smul_sub,
    Finset.sum_sub_distrib,smul_smul,Matrix.mul_apply,Matrix.transpose_apply]
  congr 1
  rw [← Finset.sum_smul]
  exact congrArg (· • P) (Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul,mul_comm])

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.positions
#print axioms SectorGap.LocalOrder.Wick.order_slot
#print axioms SectorGap.LocalOrder.Wick.order_row
#print axioms SectorGap.LocalOrder.Wick.hit_row
