import Su2Mass.Telescoping

/-! The factorial price is explicit. The estimate includes the top exterior coefficient and both exceptional branches of the ordered-word formula for a nonempty slot space. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

variable [NeZero n]
variable {A B : Matrix (Fin n) (Fin n) ℂ} {f : Fin k → Fin n → ℂ} {L : Fin k → ℝ}

omit [NeZero n] in
theorem source_factors (hf : ∀ j i, ‖f j i‖ ≤ L j) (π : Equiv.Perm (Fin n)) (i : Fin k → Fin n) :
    ‖((Equiv.Perm.sign π : ℤ):ℂ) * ∏ j, f j (π (i j))‖ ≤ ∏ j, L j := by
  rw [norm_mul,permutation_unit,one_mul]
  exact (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hf j _))

theorem raw_bound (ha : ∀ i j, ‖A i j‖ ≤ 1) (hf : ∀ j i, ‖f j i‖ ≤ L j) :
    ‖orderedWord n k A f‖ ≤ (n.factorial:ℝ) * ∏ j, L j := by
  have hL : ∀ j, 0 ≤ L j := fun j => (norm_nonneg _).trans (hf j 0)
  rw [orderedWord,dif_neg (NeZero.ne n)]
  split
  · dsimp only
    apply permutation_sum
    intro π
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (factor_unit fun _ => ha _ _)).trans
    exact source_factors hf π _
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hL j)

theorem raw_difference (ha : ∀ i j, ‖A i j‖ ≤ 1) (hb : ∀ i j, ‖B i j‖ ≤ 1)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ 2*t) (ht : 0 ≤ t) (hf : ∀ j i, ‖f j i‖ ≤ L j) :
    ‖orderedWord n k A f - orderedWord n k B f‖ ≤
      (n.factorial:ℝ) * ((∏ j, L j) * ((n:ℝ)*t)) := by
  have hL : ∀ j, 0 ≤ L j := fun j => (norm_nonneg _).trans (hf j 0)
  have hP : 0 ≤ ∏ j, L j := Finset.prod_nonneg fun j _ => hL j
  have hd : (((n-k)/2:ℕ):ℝ) * (2*t) ≤ (n:ℝ)*t := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast show (n-k)/2*2 ≤ n by omega) ht
  simp only [orderedWord,dif_neg (NeZero.ne n)]
  split
  · rw [← sub_div,← Finset.sum_sub_distrib]
    apply permutation_sum
    intro π
    rw [← mul_sub,norm_mul]
    refine mul_le_mul (source_factors hf π _) ?_ (norm_nonneg _) hP
    exact (factor_difference (fun i => ha _ _) (fun i => hb _ _) (fun i => he _ _)).trans hd
  · rw [sub_self,norm_zero]
    positivity

end XuGap.Su2Construction
end
