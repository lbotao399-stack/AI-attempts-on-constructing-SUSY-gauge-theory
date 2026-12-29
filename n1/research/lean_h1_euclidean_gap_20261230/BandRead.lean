import BufferGap

/-!
# A closed spectral band controlled by a single diagonal Euclidean reading

Invert the one-step damping only on a fixed bounded band. The zero cut
may have any rank and the ambient space may be trivial.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

private theorem buffer_herm (n : ℕ) (v w : H) :
    ⟪(S.buffer ^ n) v,w⟫_ℂ = ⟪v,(S.buffer ^ n) w⟫_ℂ := by
  have base (x y : H) : ⟪S.buffer x,y⟫_ℂ = ⟪x,S.buffer y⟫_ℂ := by
    unfold JointSpectrum.buffer
    rw [S.starLaw bufferSymbol_bounded]
    have real : (fun p => star (bufferSymbol p)) = bufferSymbol := by
      funext p
      exact Complex.conj_ofReal _
    rw [real]
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, base, ih, ← ContinuousLinearMap.mul_apply,
      ← pow_succ, pow_succ']

private theorem subtract_power (n : ℕ) :
    (S.buffer - S.cut 0) ^ (n+1) = S.buffer ^ (n+1) - S.cut 0 := by
  have h : S.cut 0 * S.buffer = S.cut 0 := by
    have k : Commute S.buffer (S.cut 0) := S.cut_comm bufferSymbol_bounded 0
    rw [← k.eq, S.buffer_ground]
  have a : ∀ j : ℕ, S.cut 0 * S.buffer ^ j = S.cut 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, sub_mul, mul_sub, mul_sub, S.buffer_ground, a, S.nested le_rfl,
        sub_self, sub_zero, ← pow_succ']

theorem JointSpectrum.diagonal_square (n : ℕ) (v : H) :
    ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪v,S.cut 0 v⟫_ℂ‖ =
      ‖((S.buffer - S.cut 0) ^ (n+1)) v‖ ^ 2 := by
  let T := (S.buffer - S.cut 0) ^ (n+1)
  have symm (x y : H) : ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ := by
    dsimp only [T]
    rw [subtract_power, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      inner_sub_left, inner_sub_right, buffer_herm, (S.cut_band 0).hermitian]
  have mul : T * T = S.buffer ^ ((n+1)+(n+1)) - S.cut 0 := by
    dsimp only [T]
    rw [← pow_add]
    exact subtract_power S (n+1+n)
  rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply, ← mul, ContinuousLinearMap.mul_apply,
    ← symm, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

theorem JointSpectrum.band_read {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (v : H) :
    ‖(S.cut d - S.cut 0) v‖ ^ 2 ≤
      Real.exp d ^ ((n+1)+(n+1)) *
        ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪v,S.cut 0 v⟫_ℂ‖ := by
  let U := S.read (undoBuffer d)
  let D := S.buffer - S.cut 0
  have u : ‖U‖ ≤ Real.exp d := by
    apply S.cost (undoBuffer_bounded _)
    intro p
    rw [undoBuffer, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (energySymbol_unit _ _)).trans
    exact Real.exp_le_exp.mpr ((min_le_right _ _).trans (max_eq_left hd).le)
  have ub : U * S.buffer = S.buffer * U := by
    unfold U JointSpectrum.buffer
    rw [← S.mul (undoBuffer_bounded d) bufferSymbol_bounded,
      ← S.mul bufferSymbol_bounded (undoBuffer_bounded d)]
    simp only [mul_comm]
  have up : U * S.cut 0 = S.cut 0 * U := (S.cut_comm (undoBuffer_bounded d) 0).eq
  have comm : Commute U D := by
    change U * (S.buffer - S.cut 0) = (S.buffer - S.cut 0) * U
    rw [mul_sub, sub_mul, ub, up]
  have prod : U * D = S.cut d - S.cut 0 := by
    rw [comm.eq]
    exact (sub_mul S.buffer (S.cut 0) U).trans (congrArg₂ (· - ·) (S.buffer_undo d)
      (S.undo_ground hd))
  have left : S.cut d * S.cut 0 = S.cut 0 := by
    have h : Commute (S.cut d) (S.cut 0) := S.cut_comm (energySymbol_bounded d) 0
    rw [h.eq, S.nested hd]
  have idem : IsIdempotentElem (S.cut d - S.cut 0) := by
    change (S.cut d - S.cut 0) * (S.cut d - S.cut 0) = _
    rw [sub_mul, mul_sub, mul_sub, S.nested le_rfl, left, S.nested hd, S.nested le_rfl,
      sub_self, sub_zero]
  have idn : U ^ (n+1) * D ^ (n+1) = S.cut d - S.cut 0 := by
    rw [← comm.mul_pow, prod, idem.pow_succ_eq]
  have b := (norm_pow_le' U (Nat.succ_pos n)).trans
    (pow_le_pow_left₀ (norm_nonneg _) u (n+1))
  have c : ‖(S.cut d - S.cut 0) v‖ ≤ Real.exp d ^ (n+1) * ‖(D ^ (n+1)) v‖ := by
    rw [← idn, ContinuousLinearMap.mul_apply]
    exact ((U ^ (n+1)).le_opNorm _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [S.diagonal_square, pow_add, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) c 2

#print axioms XuGap.JointSpectrum.diagonal_square
#print axioms XuGap.JointSpectrum.band_read
end XuGap
