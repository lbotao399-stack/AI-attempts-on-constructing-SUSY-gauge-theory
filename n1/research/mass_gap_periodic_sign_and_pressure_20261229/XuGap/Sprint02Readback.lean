import XuGap.Sprint02SignedJoin
import XuGap.Sprint02Window
import XuGap.Sprint02Comparison

/-! Assembly at a *single* cut in read age. The finite supported
realization can differ from the completed numerical reference. -/

noncomputable section
namespace XuGap.Sprint02
variable {G H X : ℕ → Type} {C E : Type}
  [∀ n, NormedAddCommGroup (G n)] [∀ n, NormedAddCommGroup (H n)]
  [∀ n, NormedAddCommGroup (X n)] [NormedAddCommGroup C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : Transport X C} {j N L : ℕ} {d p ε a b A r M B τ : ℝ}

open Transport

/-- B is the fixed read norm and τ allows a finite mask/tail defect.
The cut is in total age, independently of the age of the first send. -/
theorem readback (R : Comparison T G H j d p ε)
    (h : T.Bounds R.birth N a b A) (s : Reserve a b A r M) (hb : b ≤ 1) (hj : j ≤ N)
    (hB : 0 ≤ B) (hP : ∀ x, ‖T.P j x‖ ≤ B * ‖x‖)
    (layers : ℕ → Layer L E) (base : Row E) (hg : base.total = 0)
    (π₀ : E →+ C)
    (align : ‖T.P j (R.y j) - π₀ (evolve layers base j).2.total‖ ≤ τ) :
    ‖T.bare R.birth N‖ ≤
      b^j * (B * (p * ε * (4*d^2)^j) + τ) + 2 * M * r^j := by
  rw [(all_reference_ages layers base hg j).2, map_zero, sub_zero] at align
  have hx := (hP (T.mixed R.birth j - R.y j)).trans
    (mul_le_mul_of_nonneg_left (R.mixed_bound le_rfl) hB)
  rw [map_sub] at hx
  have he := (norm_add_le (T.P j (T.mixed R.birth j) - T.P j (R.y j))
    (T.P j (R.y j))).trans (add_le_add hx align)
  rw [sub_add_cancel] at he
  have hcut : ‖T.bare R.birth j‖ ≤ b^j * (B * (p * ε * (4*d^2)^j) + τ) :=
    (back_bound h hj _).trans (mul_le_mul_of_nonneg_left he (pow_nonneg h.hb _))
  have ht := norm_add_le (T.bare R.birth N - T.bare R.birth j) (T.bare R.birth j)
  rw [sub_add_cancel] at ht
  linarith only [ht, hcut, regeneration_tail h s hb hj]

/-- A normalized version for a uniformly bounded projection and a
cut mismatch at the same order. This is the form used to pick j. -/
theorem readback_budget (R : Comparison T G H j d p ε)
    (h : T.Bounds R.birth N a b A) (s : Reserve a b A r M) (hb : b ≤ 1) (hj : j ≤ N)
    (hB : 0 ≤ B) (hP : ∀ x, ‖T.P j x‖ ≤ B * ‖x‖)
    (layers : ℕ → Layer L E) (base : Row E) (hg : base.total = 0)
    (π₀ : E →+ C)
    (align : ‖T.P j (R.y j) - π₀ (evolve layers base j).2.total‖ ≤ p * ε * (4*d^2)^j) :
    ‖T.bare R.birth N‖ ≤ (B+1) * (p * ε * (4*d^2)^j) + 2 * M * r^j := by
  have hp := R.hp
  have he := R.hε
  have hp0 : 0 ≤ p := by linarith
  refine (readback R h s hb hj hB hP layers base hg π₀ align).trans ?_
  refine add_le_add ?_ le_rfl
  rw [add_mul, one_mul]
  exact mul_le_of_le_one_left (by positivity) (by simpa using pow_le_pow_left₀ h.hb hb j)

end XuGap.Sprint02

#print axioms XuGap.Sprint02.readback
#print axioms XuGap.Sprint02.readback_budget
