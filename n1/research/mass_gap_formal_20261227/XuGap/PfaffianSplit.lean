import XuGap.ComplementBlocks
import XuGap.ChargePolynomial

/-!
# Pfaffian factorization with a calibrated ordering

On a fixed splitting, equality to the product of both block
Pfaffians follows by polynomial continuation from one regular
point where the sign is known. No regularity is required of the
target matrix or of its complementary block.
-/

noncomputable section
open Matrix Set Filter Topology
namespace XuGap

variable {I L P : Type*}

def selectedBlock (e : (Paired L ⊕ Paired P) ≃ I) (A : CBlock I) : CBlock (Paired L) :=
  A.submatrix (fun i => e (Sum.inl i)) (fun i => e (Sum.inl i))

theorem selectedBlock_skew (e : (Paired L ⊕ Paired P) ≃ I) {A : CBlock I} (ha : Aᵀ = -A) :
    (selectedBlock e A)ᵀ = -selectedBlock e A := by
  rw [selectedBlock, transpose_submatrix, ha]
  rfl

variable [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P]

theorem separated_det [Fintype I] [DecidableEq I]
    (e : (Paired L ⊕ Paired P) ≃ I) (A : CBlock I) (h : separatedRows e A) :
    A.det = (selectedBlock e A).det * (remainingBlock e A).det := by
  let B := A.submatrix (fun i => e (Sum.inr i)) (fun i => e (Sum.inl i))
  have he : A.submatrix e e =
      fromBlocks (selectedBlock e A) 0 B (remainingBlock e A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact h i j
    | inr i => cases j <;> rfl
  rw [← det_submatrix_equiv_self e A, he, det_fromBlocks_zero₁₂]

theorem analytic_equal_of_square {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (hs : ∀ z, f z ^ 2 = g z ^ 2) (h₀ : f 0 = g 0) (hn : f 0 ≠ 0) : f = g := by
  have hc : ContinuousAt (fun z => f z + g z) 0 :=
    (hf 0 (mem_univ _)).continuousAt.add (hg 0 (mem_univ _)).continuousAt
  have h : f 0 + g 0 ≠ 0 := by
    rw [← h₀, ← two_mul]
    exact mul_ne_zero (by norm_num) hn
  apply hf.eq_of_eventuallyEq hg (z₀ := 0)
  filter_upwards [hc.eventually_ne h] with z hz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hs z) with he | he
  · exact he
  · exact (hz (by rw [he, neg_add_cancel])).elim

variable {n : ℕ} [NeZero n]

theorem orientedPf_split (e : (Paired L ⊕ Paired P) ≃ FullSlot n)
    (A C : CBlock (FullSlot n)) (ha : Aᵀ = -A) (hc : Cᵀ = -C)
    (hs : separatedRows e A) (ht : separatedRows e C)
    (h₀ : orientedPf C = orderedPf (selectedBlock e C) * orderedPf (remainingBlock e C))
    (hn : orientedPf C ≠ 0) :
    orientedPf A = orderedPf (selectedBlock e A) * orderedPf (remainingBlock e A) := by
  let B := fun z : ℂ => C + z • (A-C)
  have hsk (z : ℂ) : (B z)ᵀ = -B z := by
    simp only [B, transpose_add, transpose_sub, transpose_smul, hc, ha]
    module
  have hsp (z : ℂ) : separatedRows e (B z) := by
    intro i j
    simp only [B, add_apply, smul_apply, sub_apply, hs i j, ht i j, sub_zero, smul_zero, add_zero]
  have hsquare (z : ℂ) : orientedPf (B z) ^ 2 =
      (orderedPf (selectedBlock e (B z)) * orderedPf (remainingBlock e (B z))) ^ 2 := by
    rw [orientedPf_square_full _ (hsk z), separated_det e _ (hsp z), mul_pow,
      orderedPf_square _ (selectedBlock_skew e (hsk z)),
      orderedPf_square _ (remainingBlock_skew e (hsk z))]
  have hb (i j : FullSlot n) : AnalyticOnNhd ℂ (fun z => B z i j) univ := by
    simp only [B, add_apply, smul_apply, smul_eq_mul]
    exact analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const)
  have hf : AnalyticOnNhd ℂ (fun z => orientedPf (B z)) univ :=
    matrixLine_pf (fun i j => hb (physicalOrder n i) (physicalOrder n j))
  have hg : AnalyticOnNhd ℂ (fun z => orderedPf (selectedBlock e (B z)) *
      orderedPf (remainingBlock e (B z))) univ :=
    (matrixLine_pf (A := fun z => selectedBlock e (B z))
      (fun i j => hb (e (Sum.inl i)) (e (Sum.inl j)))).mul
    (matrixLine_pf (A := fun z => remainingBlock e (B z))
      (fun i j => hb (e (Sum.inr i)) (e (Sum.inr j))))
  have he := analytic_equal_of_square hf hg hsquare (by simpa [B] using h₀) (by simpa [B] using hn)
  simpa [B] using congrFun he 1

end XuGap

#print axioms XuGap.selectedBlock_skew
#print axioms XuGap.separated_det
#print axioms XuGap.analytic_equal_of_square
#print axioms XuGap.orientedPf_split
