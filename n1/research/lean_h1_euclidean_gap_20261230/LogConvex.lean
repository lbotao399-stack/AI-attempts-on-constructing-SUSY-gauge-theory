import BandRead

/-!
# Log-convex norms for symmetric powers
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {T : H →L[ℂ] H}
    (symm : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ)

include symm in
theorem iter_logConvex (v : H) (n : ℕ) :
    ‖(T ^ (n+1)) v‖ ^ 2 ≤ ‖(T ^ n) v‖ * ‖(T ^ (n+2)) v‖ := by
  let x := (T ^ n) v
  have a : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T (T x)‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) x (T (T x))
    rw [← symm x (T x),inner_self_eq_norm_sq_to_K] at h
    simpa using h
  simpa only [pow_succ', ContinuousLinearMap.mul_apply] using a

include symm in
theorem iter_pos (v : H) (h : T v ≠ 0) (n : ℕ) :
    0 < ‖(T ^ n) v‖ := by
  have ha : v ≠ 0 := by rintro rfl; exact h (map_zero _)
  induction n using Nat.twoStepInduction with
  | zero => simpa using norm_pos_iff.mpr ha
  | one => simpa using norm_pos_iff.mpr h
  | more n _ ih =>
    have hp := (sq_pos_of_pos ih).trans_le (iter_logConvex symm v n)
    exact pos_of_mul_pos_right hp (norm_nonneg _)

theorem JointSpectrum.reduced_symm (S : JointSpectrum H) (x y : H) :
    ⟪(S.buffer - S.cut 0) x,y⟫_ℂ = ⟪x,(S.buffer - S.cut 0) y⟫_ℂ := by
  have h : ⟪S.buffer x,y⟫_ℂ = ⟪x,S.buffer y⟫_ℂ := by
    unfold JointSpectrum.buffer
    rw [S.starLaw bufferSymbol_bounded]
    have real : (fun p => star (bufferSymbol p)) = bufferSymbol := by
      funext p
      exact Complex.conj_ofReal _
    rw [real]
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, inner_sub_left,
      inner_sub_right, h, (S.cut_band 0).hermitian]

#print axioms XuGap.iter_logConvex
#print axioms XuGap.iter_pos
#print axioms XuGap.JointSpectrum.reduced_symm
end XuGap
