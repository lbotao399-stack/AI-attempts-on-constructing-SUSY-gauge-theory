import XuGap.Sprint78NeutralPair

/-!
# Uncompressed diagonal entries of the two original charged readers
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable [NeZero n]

theorem exact_signal (n : ℕ) [NeZero n] (he : 0 < ε) :
    (n:ℝ) * ‖signal n ε‖ = Real.sqrt 2 * ε / 2 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [signal, norm_mul, norm_div, norm_inv, abs_inv, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, show ‖(2:ℂ)‖=(2:ℝ) by norm_num, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos he, one_mul]
  field_simp
  ring

omit [NeZero n] in
theorem reader_weight (n : ℕ) (i : Fin 2) {r : ℝ}
    (gram : closeGram (fun j => sample n (preferred j)) r) :
    1 - r ≤ ‖reader n i‖^2 := by
  have e := gram (readingColumn i) (readingColumn i)
  rw [if_pos rfl] at e
  have a := split_norm 1 ⟪reader n i, reader n i⟫_ℂ
  rw [norm_one] at a
  have b : ‖⟪reader n i, reader n i⟫_ℂ‖ = ‖reader n i‖^2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  change ‖1 - ⟪reader n i, reader n i⟫_ℂ‖ ≤ r at e
  linarith only [a,b,e]

/-- Keep the whole diagonal signal. The error budget is per column. -/
theorem diagonal_entry (M : Op n) (he : 0 < ε) (i : Fin 2) {δ : ℝ}
    (err : (n:ℝ) * ‖bandDirac M (initial n i) - signal n ε • sample n (neutralResponse i)‖ ≤ δ) :
    (Real.sqrt 2 * ε / 2 * ‖reader n i‖ - δ) * ‖reader n i‖ ≤
      (n:ℝ) * ‖⟪reader n i, bandDirac M (initial n i)⟫_ℂ‖ := by
  let R := reader n i
  let v := signal n ε • sample n (neutralResponse i)
  let y := bandDirac M (initial n i)
  have diag : ⟪R, sample n (neutralResponse i)⟫_ℂ = ⟪R,R⟫_ℂ := by
    unfold R reader
    rw [response_grid, if_pos rfl]
  have main : (n:ℝ) * ‖⟪R,v⟫_ℂ‖ = Real.sqrt 2 * ε / 2 * ‖R‖^2 := by
    unfold v
    rw [inner_smul_right, diag, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ← mul_assoc, exact_signal n he]
  have a := split_norm ⟪R,v⟫_ℂ ⟪R,y⟫_ℂ
  rw [← inner_sub_right] at a
  have b := norm_inner_le_norm (𝕜:=ℂ) R (v-y)
  rw [norm_sub_rev v y] at b
  change (n:ℝ) * ‖y-v‖ ≤ δ at err
  change (Real.sqrt 2 * ε / 2 * ‖R‖ - δ) * ‖R‖ ≤ (n:ℝ) * ‖⟪R,y⟫_ℂ‖
  linarith only [main, mul_le_mul_of_nonneg_left (a.trans (add_le_add b le_rfl))
    (Nat.cast_nonneg n), mul_le_mul_of_nonneg_right err (norm_nonneg R)]

/-- With the original graph reality, each diagonal lower bound applies to
every superposition of the two columns, with no square-root-of-two loss. -/
theorem diagonal_receiver (d : Band U B) (he : 0 < ε) (ht : 0 ≤ t)
    (high : ∀ w ∈ (trialMinus n)ᗮ ⊓ (physicalPlus n)ᗮ,
      ‖w‖ ≤ 6*(n:ℝ)*‖pr (occupied d.F)ᗮ w‖)
    (lowB : ∀ b ∈ trialMinus n, (n:ℝ)*‖pr (occupied d.F)ᗮ b‖ ≤ t*‖b‖)
    (lowA : ∀ p ∈ trialPlus n, (n:ℝ)*‖pr (occupied d.F) p‖ ≤ t*‖p‖)
    (i : Fin 2) (hr : 0 < ‖reader n i‖) {δ : ℝ}
    (err : (n:ℝ)*‖bandDirac d.F (initial n i) - signal n ε • sample n (neutralResponse i)‖ ≤ δ) :
    let F := occupied d.F
    let L := receiver (physicalPlus n) F (trialMinus n)
    ∀ b ∈ trialMinus n, (Real.sqrt 2 * ε / 2 * ‖reader n i‖ - δ - 6*t^2) * ‖b‖ ≤
      (n:ℝ)*‖pr L (pr F b)‖ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have read := diagonal_entry d.F he i err
  have act := band_binding (physicalPlus n) (occupied d.F) (onFields d.F)
    (bandDirac d.F) (band_graph d).1 (band_action d.F)
  rw [act] at read
  have mixed := charged_mixed hn ht (trial_minus n) high (initial_in n i)
    (trial_plus n (reader_in n i)) (lowB _ (initial_in n i)) (lowA _ (reader_in n i))
  have z := le_of_mul_le_mul_right (read.trans mixed) hr
  rw [show ‖initial n i‖ = 1 from unit_opposite _, mul_one] at z
  intro F L b hb
  have q := receiver_scalar d i b hb
  dsimp only at q
  dsimp only [L,F]
  rw [q, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr z) (norm_nonneg _)

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.exact_signal
#print axioms XuGap.Sprint78.reader_weight
#print axioms XuGap.Sprint78.diagonal_entry
#print axioms XuGap.Sprint78.diagonal_receiver
