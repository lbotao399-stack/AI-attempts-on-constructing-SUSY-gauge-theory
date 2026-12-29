import XuGap.BufferSymbol

/-!
# One Euclidean time step detects the vacuum-sector energy gap

Everything is read in the joint translation calculus. The projection here is
the whole zero-energy band. No vacuum multiplicity assumption is made.
-/
noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.buffer_ground : S.buffer * S.cut 0 = S.cut 0 := by
  rw [buffer, cut, ← S.mul bufferSymbol_bounded (energySymbol_bounded _)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ 0
  · simp [energySymbol, hp, bufferSymbol, max_eq_right hp]
  · simp [energySymbol, hp]

theorem JointSpectrum.undo_ground {e : ℝ} (he : 0 ≤ e) :
    S.cut 0 * S.read (undoBuffer e) = S.cut 0 := by
  rw [cut, ← S.mul (energySymbol_bounded _) (undoBuffer_bounded _)]
  congr 1
  funext p
  by_cases hp : p.1 ≤ 0
  · simp [energySymbol, hp, undoBuffer, hp.trans he, max_eq_right hp,
      min_eq_left (le_max_right e 0)]
  · simp [energySymbol, hp]

/-- Remove the entire closed low band before taking the pointwise bound.
The symbol at a positive energy below the cut need not be one. -/
theorem JointSpectrum.buffer_of_flat_cut {e : ℝ} (flat : S.cut e = S.cut 0) :
    ‖S.buffer - S.cut 0‖ ≤ Real.exp (-e) := by
  have a : S.buffer * S.cut e = S.cut 0 := by rw [flat, S.buffer_ground]
  have b := bufferSymbol_bounded.product (energySymbol_bounded e)
  have h := S.cost (bufferSymbol_bounded.diff b) (Real.exp (-e))
  rw [S.sub bufferSymbol_bounded b, S.mul bufferSymbol_bounded (energySymbol_bounded e)] at h
  rw [← a]
  apply h
  intro p
  by_cases hp : p.1 ≤ e
  · simp [energySymbol, hp, (Real.exp_pos _).le]
  · simp only [energySymbol, if_neg hp, mul_zero, sub_zero, bufferSymbol_norm]
    exact Real.exp_le_exp.mpr (neg_le_neg ((le_of_not_ge hp).trans (le_max_left _ _)))

/-- A strict bound forces the entire *closed* band to be vacuum.
Strictness avoids silently discarding spectral mass at the upper endpoint. -/
theorem JointSpectrum.flat_cut_of_buffer {e : ℝ} (he : 0 ≤ e)
    (small : ‖S.buffer - S.cut 0‖ < Real.exp (-e)) : S.cut e = S.cut 0 := by
  have u : ‖S.read (undoBuffer e)‖ ≤ Real.exp e := by
    apply S.cost (undoBuffer_bounded _)
    intro p
    rw [undoBuffer, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (energySymbol_unit _ _)).trans
    exact Real.exp_le_exp.mpr ((min_le_right _ _).trans (max_eq_left he).le)
  have c : ‖S.cut e - S.cut 0‖ < 1 := by
    calc
      _ = ‖(S.buffer - S.cut 0) * S.read (undoBuffer e)‖ := by
        rw [sub_mul, S.buffer_undo, S.undo_ground he]
      _ ≤ _ := norm_mul_le _ _
      _ ≤ ‖S.buffer - S.cut 0‖ * Real.exp e :=
        mul_le_mul_of_nonneg_left u (norm_nonneg _)
      _ < Real.exp (-e) * Real.exp e := mul_lt_mul_of_pos_right small (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have left : S.cut e * S.cut 0 = S.cut 0 := by
    have h : Commute (S.cut e) (S.cut 0) := S.cut_comm (energySymbol_bounded e) 0
    rw [h.eq, S.nested he]
  have idem : (S.cut e - S.cut 0) * (S.cut e - S.cut 0) = S.cut e - S.cut 0 := by
    rw [sub_mul, mul_sub, mul_sub, S.nested le_rfl, left, S.nested he, S.nested le_rfl,
      sub_self, sub_zero]
  by_contra neq
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr neq)
  have b := norm_mul_le (S.cut e - S.cut 0) (S.cut e - S.cut 0)
  rw [idem] at b
  exact (not_lt_of_ge b) (mul_lt_of_lt_one_right pos c)

theorem JointSpectrum.gap_iff_buffer :
    (∃ e : ℝ, 0 < e ∧ S.cut e = S.cut 0) ↔ ‖S.buffer - S.cut 0‖ < 1 := by
  constructor
  · rintro ⟨e,he,h⟩
    exact (S.buffer_of_flat_cut h).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  · intro h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have hp := (norm_nonneg _).trans_lt hr
    have he := neg_pos.mpr (Real.log_neg hp hr')
    refine ⟨-Real.log r, he, S.flat_cut_of_buffer he.le ?_⟩
    rwa [neg_neg, Real.exp_log hp]

/-- Quantitative operator-norm convergence at every positive integral time. -/
theorem JointSpectrum.buffer_iterates {e : ℝ} (flat : S.cut e = S.cut 0) (n : ℕ) :
    ‖S.buffer ^ (n+1) - S.cut 0‖ ≤ Real.exp (-e) ^ (n+1) := by
  have h : S.cut 0 * S.buffer = S.cut 0 := by
    have k : Commute S.buffer (S.cut 0) := S.cut_comm bufferSymbol_bounded 0
    rw [← k.eq, S.buffer_ground]
  have a : ∀ j : ℕ, S.cut 0 * S.buffer ^ j = S.cut 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, h]
  induction n with
  | zero => simpa using S.buffer_of_flat_cut flat
  | succ n ih =>
    have hstep : (S.buffer - S.cut 0) * (S.buffer ^ (n+1) - S.cut 0) =
        S.buffer ^ (n+1+1) - S.cut 0 := by
      rw [sub_mul,mul_sub,mul_sub, S.buffer_ground, a, S.nested le_rfl,
        sub_self, sub_zero, ← pow_succ']
    rw [← hstep, pow_succ' _ (n+1)]
    exact (norm_mul_le _ _).trans (mul_le_mul (S.buffer_of_flat_cut flat) ih
      (norm_nonneg _) (Real.exp_pos _).le)

#print axioms XuGap.JointSpectrum.buffer_ground
#print axioms XuGap.JointSpectrum.undo_ground
#print axioms XuGap.JointSpectrum.buffer_of_flat_cut
#print axioms XuGap.JointSpectrum.flat_cut_of_buffer
#print axioms XuGap.JointSpectrum.gap_iff_buffer
#print axioms XuGap.JointSpectrum.buffer_iterates

end XuGap
