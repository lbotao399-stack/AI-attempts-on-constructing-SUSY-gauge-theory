import XuGap.FilledScale

/-!
# Existence of the uniform threshold in Limits (5)

No onset depending on the total number of groups occurs here.
-/

noncomputable section
open Real
namespace XuGap.Filled

theorem dominates {x c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hx : 1 ≤ x) (hy : 16*B ≤ c*x) :
    B*(1+x) ≤ c * exp ((19/20)*x) := by
  have hx' : 0 ≤ x := by linarith
  have h := pow_div_factorial_le_exp (x/2) (by positivity : 0 ≤ x/2) 2
  norm_num [Nat.factorial] at h
  have he : exp (x/2) ≤ exp ((19/20)*x) := exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left (h.trans he) hc.le, mul_le_mul_of_nonneg_right hx hB,
    mul_le_mul_of_nonneg_right hy hx']

variable (S : Scale)

theorem Scale.large (B : ℝ) (hB : 0 ≤ B) :
    ∃ q : ℕ, ∀ l ≥ q, B * (1 + S.d l) ≤ S.A l := by
  have ht : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (16*B/S.c) / log 3)
  refine ⟨q, ?_⟩
  intro l h
  have hs := ((div_lt_iff₀ ht).mp hq).le.trans ((S.lower q).trans (S.mono h))
  obtain ⟨hx,hy⟩ := max_le_iff.mp hs
  exact dominates S.hc hB hx (by rw [mul_comm S.c]; exact (div_le_iff₀ S.hc).mp hy)

theorem Scale.threshold : Nonempty (Onset S) := by
  let B := 5 + 2*S.δ + 2*S.p*S.κ*S.F + S.F
  have hp := S.hp
  have hk := S.hk
  have hd := S.hd
  have hF := S.hF
  have hb : 0 ≤ 2*S.p*S.κ*S.F := by positivity
  obtain ⟨q, hq⟩ := S.large B (by unfold B; positivity)
  refine ⟨⟨q, exp (S.F * (1 + S.d q)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact one_le_exp_iff.mpr (mul_nonneg hF (add_nonneg zero_le_one (S.nonneg q)))
  · intro l h
    have hx : log (4*(1+S.T l)) ≤ S.F*(1+S.d q) :=
      (S.linear l).trans <| mul_le_mul_of_nonneg_left
        (add_le_add_left (S.mono h.le) _) hF
    have ht := S.hT l
    have hy := (log_le_iff_le_exp (by positivity : 0 < 4*(1+S.T l))).mp hx
    linarith
  · intro l h
    refine le_trans ?_ (hq l h)
    have hl := S.nonneg l
    unfold B Scale.a
    linarith [mul_nonneg hb hl, mul_nonneg hF hl]
  · intro l h
    refine le_trans ?_ (hq l h)
    have hl := S.nonneg l
    unfold B
    linarith [mul_nonneg hb hl, mul_nonneg hF hl, mul_nonneg hd hl]
  · intro l h
    refine le_trans ?_ (hq l h)
    have hl := S.nonneg l
    have hu := mul_le_mul_of_nonneg_left (S.shifts l) (by positivity : 0 ≤ 2*S.p*S.κ)
    unfold Scale.H B
    linarith [S.linear l, mul_nonneg hd hl]

#print axioms XuGap.Filled.dominates
#print axioms XuGap.Filled.Scale.large
#print axioms XuGap.Filled.Scale.threshold

end XuGap.Filled
