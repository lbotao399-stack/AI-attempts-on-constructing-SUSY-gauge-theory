import RetainedPaths.Activities

/-! A long contraction has at most one nonzero column and the receiving scale is one. Short contractions still see an entire row and use the square-sum bound. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

theorem raise_at {r : Fin (k+1)} {l : label A C k i} (ε : ℝ)
    (t : shortTag A C k l = some r) :
    raise A C k ε l = Real.exp ((r.val:ℝ)/2) := by
  cases l with
  | inl v =>
    have h : v = r := Option.some.inj t
    subst v
    rfl
  | inr p => simp [shortTag] at t

theorem small_pair (ha : 0 ≤ α) (x : Ω) (i j : Fin n) (r : Fin (k+1))
    (l : label A C k j) (ε : ℝ) :
    raise A C k (i := i) ε (Sum.inl r) * raise A C k ε l *
        ‖pairRead A C k x i j (Sum.inl r) l‖ ≤ C.price i j := by
  simp only [pairRead,Sum.elim_inl]
  by_cases t : shortTag A C k l = some r
  · rw [if_pos t, raise_at A C k ε t]
    simp only [raise,Sum.elim_inl,← Real.exp_add,add_halves]
    exact layer_bound (C.get i j) ha x r.val
  rw [if_neg t,norm_zero,mul_zero]
  exact C.nonneg _ _

theorem single_pair (he : 0 < ε) (x : Ω) (j : Fin n) (p : sends C k i)
    (l : label A C k j) :
    (raise A C k (i := i) ε (Sum.inr (Sum.inr p)) * raise A C k ε l *
        ‖pairRead A C k x i j (Sum.inr (Sum.inr p)) l‖)^2 ≤
    if j = p.1 then (ε⁻¹*(C.get i p.1).bound p.2.val)^2 else 0 := by
  simp only [pairRead,Sum.elim_inr]
  by_cases t : j = p.1 ∧ shortTag A C k l = some 0
  · rw [if_pos t,if_pos t.1,raise_at A C k ε t.2]
    simp only [raise,Sum.elim_inr,Fin.val_zero,Nat.cast_zero,zero_div,Real.exp_zero,mul_one]
    exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr he).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((C.get i p.1).controls _ _) (inv_pos.mpr he).le) _
  rw [if_neg t,norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  split <;> positivity

theorem contraction_total (ha : 0 ≤ α) (he : 0 < ε)
    (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (x : Ω) (l : label A C k i)
    (τ : ∀ j, label A C k j) :
    ∑ j, (raise A C k ε l * raise A C k ε (τ j) *
      ‖pairRead A C k x i j l (τ j)‖)^2 ≤ (pairCap A C k b ε l)^2 := by
  rcases l with r|(p|p)
  · refine (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ ?_
      (small_pair A C k ha x i j r (τ j) ε) 2)).trans (q i)
    exact mul_nonneg (mul_nonneg (raise_pos A C k he _).le (raise_pos A C k he _).le)
      (norm_nonneg _)
  · simp [pairRead,pairCap]
  · refine (Finset.sum_le_sum fun j _ => single_pair A C k he x j p (τ j)).trans ?_
    simp [pairCap]

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.raise_at
#print axioms XuGap.RetainedPaths.small_pair
#print axioms XuGap.RetainedPaths.single_pair
#print axioms XuGap.RetainedPaths.contraction_total
