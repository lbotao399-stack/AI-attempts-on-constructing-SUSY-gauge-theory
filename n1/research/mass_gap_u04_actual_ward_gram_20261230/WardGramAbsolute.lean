import XuGap.WardGramBounds
import XuGap.WardGramLength

/-!
# Absolute control before division, including the massless endpoint
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n k : ℕ}

theorem len_order (v : Slot n → ℂ) : len (orderRow v) = len v := by
  have h : len (orderRow v) ^ 2 = len v ^ 2 := by
    rw [len_sq,len_sq]
    exact Equiv.sum_comp (slotOrder n).symm (fun i => ‖v i‖ ^ 2)
  nlinarith [len_nonneg (orderRow v),len_nonneg v]

attribute [local instance] slot_nonzero
variable [NeZero n] (β : ℝ) (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)

theorem normalize_word : ‖fieldWord U m k f‖ =
    (∏ i, len (f i)) * ‖fieldWord U m k (fun i => normalized (f i))‖ := by
  let g := orderRows (fun i => normalized (f i))
  have eq : (fun i => (len (f i):ℂ) • g i) = orderRows f := by
    funext i j
    exact congrFun (restore (f i)) ((slotOrder n).symm j)
  have he := (linearWord (kernel U m) k).map_smul_univ
    (fun i => (len (f i):ℂ)) g
  rw [eq,smul_eq_mul] at he
  have e := congrArg norm he
  rw [norm_mul,norm_prod] at e
  have t (i : Fin k) : ‖(len (f i):ℂ)‖ = len (f i) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (len_nonneg _)]
  simp only [t] at e
  exact e

theorem unit_word (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : m ≤ 1) (hf : ∀ i, len (f i) ≤ 1) :
    ‖fieldWord U m k f‖ ≤ 1 := by
  have he : energy (Matrix.of (orderRows f)) ≤ k := by
    rw [energy_rows]
    calc
      _ ≤ ∑ _ : Fin k, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change len (orderRow (f i)) ^ 2 ≤ 1
        rw [len_order]
        nlinarith [len_nonneg (f i), hf i]
      _ = _ := by simp
  have h := block_unit (kernel U m) (Matrix.of (orderRows f))ᵀ (Matrix.of (orderRows f))
    (kernel_contract β U m ha hm ht) (by rw [energy_transpose,Fintype.card_fin];linarith)
  change ‖(augmented U m f).det‖ ≤ 1 at h
  rw [← live_square β U m f e ha hm,norm_pow] at h
  nlinarith

theorem absolute (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : m ≤ 1) :
    ‖fieldWord U m k f‖ ≤ ∏ i, len (f i) := by
  rw [normalize_word]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => len_nonneg _)
    (unit_word β U m _ e ha hm ht fun i => len_normalized (f i))

#print axioms XuGap.WardGram.len_order
#print axioms XuGap.WardGram.normalize_word
#print axioms XuGap.WardGram.unit_word
#print axioms XuGap.WardGram.absolute

end XuGap.WardGram
