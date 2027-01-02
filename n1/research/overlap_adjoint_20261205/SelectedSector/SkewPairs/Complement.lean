import SkewPairs.Rotation

/-! On an even space the two smallest Gram eigenvalues agree. A simple minimum would give an invertible odd skew complement, even when the minimum is zero. -/
namespace XuGap.SkewPairs
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {N : ℕ}
local notation "I" => Fin (N+2)
local notation "j" => Fin.succ (0 : Fin (N+1))
local notation "tail" => fun l : Fin N => Fin.succ (Fin.succ l)
variable (A : Matrix (Fin (N+2)) (Fin (N+2)) ℂ) (d : Fin (N+2) → ℝ)
    (sk : Aᵀ = -A) (g : Aᴴ * A = diagonal (fun i => (d i : ℂ)))
    (m : Monotone d) (nn : ∀ i, 0 ≤ d i) (even : Even N)
local notation "G" => diagonal (fun i => (d i : ℂ))

include sk g m even

theorem equal : d 0 = d j := by
  by_contra h
  have lt : d 0 < d j := lt_of_le_of_ne (m (Fin.zero_le _)) h
  have z (i : I) : A 0 i = 0 := by
    by_cases t : i = 0
    · rw [t,zero_diagonal A sk]
    by_contra u
    have v : j ≤ i := by
      refine Fin.cases (motive:=fun x : I => x ≠ 0 → j ≤ x) ?_ (fun l _ => Fin.succ_le_succ_iff.mpr (Fin.zero_le l)) i t
      exact fun f => (f rfl).elim
    exact (lt.trans_le (m v)).ne (support A d sk g _ _ u)
  have a : d 0 = 0 := by rw [← squares A d sk g]; simp [z]
  let B := A.submatrix (Fin.succ : Fin (N+1) → I) Fin.succ
  have b : Bᵀ = -B := by
    ext i l
    exact skew A sk i.succ l.succ
  have y := congrArg Matrix.det b
  have odd : Odd (N+1) := by
    obtain ⟨l,hl⟩ := even
    exact ⟨l,by omega⟩
  rw [det_transpose,det_neg,Fintype.card_fin,odd.neg_one_pow,neg_one_mul] at y
  have det : B.det = 0 := neg_eq_self.mp y.symm
  have gram : Bᴴ*B = diagonal (fun i => (d i.succ : ℂ)) := by
    ext i l
    have e := congrArg (fun W => W i.succ l.succ) g
    simpa [B,Matrix.mul_apply,Fin.sum_univ_succ,z,diagonal_apply] using e
  have e := congrArg Matrix.det gram
  rw [det_mul,det, mul_zero,det_diagonal] at e
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr
    (((a ▸ lt : 0 < d j)).trans_le (m (show j ≤ i.succ from Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))).ne')) e.symm

theorem first :
    ∃ T : Matrix I I ℂ, Tᴴ*T = 1 ∧ G*T = T*G ∧ ∀ l, l≠j → (Tᵀ*A*T) 0 l = 0 :=
  rotate A d 0 j (Fin.succ_ne_zero _).symm (equal A d sk g m even)
    (fun l h => ⟨fun e => h (e ▸ zero_diagonal A sk 0),support A d sk g 0 l h⟩)

end

/-! One saturated row fixes its partner by skew symmetry and equality of their two squared norms. Deleting both leaves the given tail diagonal. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {N : ℕ}
local notation "I" => Fin (N+2)
local notation "j" => Fin.succ (0 : Fin (N+1))
local notation "tail" => fun l : Fin N => Fin.succ (Fin.succ l)
variable (A : Matrix (Fin (N+2)) (Fin (N+2)) ℂ) (d : Fin (N+2) → ℝ)
    (sk : Aᵀ = -A) (g : Aᴴ * A = diagonal (fun i => (d i : ℂ)))
    (m : Monotone d) (nn : ∀ i, 0 ≤ d i) (even : Even N)
local notation "G" => diagonal (fun i => (d i : ℂ))
variable (y : ∀ l, l ≠ Fin.succ (0 : Fin (N+1)) → A 0 l = 0) (q : d 0 = d (Fin.succ (0 : Fin (N+1))))
local notation "B" => A.submatrix tail tail
local notation "u" => fun i : Fin N => d (tail i)

include sk

theorem skew_tail : (B)ᵀ = -B := by
  ext i l
  exact skew A sk (tail i) (tail l)

include g y

theorem entry : ‖A 0 j‖^2 = d 0 := by
  rw [← squares A d sk g,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  intro i _ h
  rw [y i h,norm_zero,zero_pow (by decide)]

include q

theorem partner (l : I) (t : l ≠ 0) : A j l = 0 := by
  have h : ∑ i ∈ Finset.univ.erase (0:I), ‖A j i‖^2 = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),squares A d sk g,
      skew A sk 0 j,norm_neg,entry A d sk g y,q,sub_self]
  have v := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h l
    (Finset.mem_erase.mpr ⟨t,Finset.mem_univ _⟩)
  simpa using v

theorem gram_tail : (B)ᴴ * B = diagonal (fun i => (u i : ℂ)) := by
  ext i l
  have e := congrArg (fun W => W (tail i) (tail l)) g
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ] at e
  rw [y (tail l) (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _)),
    partner A d sk g y q (tail l) (Fin.succ_ne_zero _),mul_zero,mul_zero,zero_add,zero_add] at e
  simpa [Matrix.mul_apply,diagonal_apply] using e

end

end
end XuGap.SkewPairs
#print axioms XuGap.SkewPairs.equal
#print axioms XuGap.SkewPairs.first
#print axioms XuGap.SkewPairs.skew_tail
#print axioms XuGap.SkewPairs.entry
#print axioms XuGap.SkewPairs.partner
#print axioms XuGap.SkewPairs.gram_tail
