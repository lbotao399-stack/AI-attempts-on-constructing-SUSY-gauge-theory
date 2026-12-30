import Recon.Proof.VacTools
import Recon.Stmt.Vacuum
/-! For `WordNorm`: the points `(0, s k)`, `k` in a cube, their number, their size, and the spacelike distance of the tests moved by them. -/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag Finset

namespace Recon.Vac.WN

/-- The points `(0, s k)` for `k ∈ [-M,M]³`. -/
def pts (s M : ℕ) : Finset E4 := (box M).image fun k => pt fun i => s * k i

theorem pt_succ (k : Fin 3 → ℤ) (i : Fin 3) : pt k i.succ = k i := by simp [pt]
theorem pt_zero (k : Fin 3 → ℤ) : pt k 0 = 0 := by simp [pt]

theorem card_pts {s : ℕ} (hs : 0 < s) (M : ℕ) : (pts s M).card = (2 * M + 1) ^ 3 := by
  rw [pts, card_image_of_injective, box, Fintype.card_piFinset]
  · simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    congr 1; omega
  · intro k k' h
    funext i
    have := congrArg (fun x : E4 => x i.succ) h
    simp only [pt_succ] at this
    have e : (s : ℤ) * k i = s * k' i := by exact_mod_cast this
    exact Int.eq_of_mul_eq_mul_left (by positivity) e

theorem zero_mem_pts (s M : ℕ) : pt (fun i => s * (0 : Fin 3 → ℤ) i) ∈ pts s M :=
  mem_image_of_mem _ (by simp [box])

/-- The number of points and their size, with `M = ⌊m / 2s⌋`. -/
theorem pts_count {s : ℕ} (hs : 0 < s) (m : ℕ) : (m : ℝ) ^ 3 ≤ (2 * s) ^ 3 * (pts s (m / (2 * s))).card := by
  rw [card_pts hs]
  push_cast
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have h := Nat.lt_div_mul_add (a := m) (b := 2 * s) (by omega)
  have : m ≤ 2 * s * (2 * (m / (2 * s)) + 1) := by nlinarith [Nat.zero_le (s * (m / (2 * s)))]
  exact_mod_cast this

theorem pts_size {s m : ℕ} {y : E4} (hy : y ∈ pts s (m / (2 * s))) : y 0 = 0 ∧ spaceSq y ≤ (m : ℝ) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
  refine ⟨pt_zero _, ?_⟩
  have h2 : 2 * (s * (m / (2 * s))) ≤ m := by rw [← mul_assoc]; exact Nat.mul_div_le m (2 * s)
  have h2' : 2 * ((s : ℝ) * (m / (2 * s) : ℕ)) ≤ m := by exact_mod_cast h2
  generalize m / (2 * s) = M at hk h2'
  have b (i : Fin 3) : ((s : ℝ) * k i) ^ 2 ≤ (m / 2 : ℝ) ^ 2 := by
    have := mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
    have a1 : -(M : ℝ) ≤ k i := by exact_mod_cast this.1
    have a2 : (k i : ℝ) ≤ M := by exact_mod_cast this.2
    have s0 : (0 : ℝ) ≤ s := by positivity
    refine sq_le_sq' ?_ ?_ <;> nlinarith [mul_le_mul_of_nonneg_left a1 s0, mul_le_mul_of_nonneg_left a2 s0]
  simp only [spaceSq, pt_succ, Fin.sum_univ_three]
  push_cast
  nlinarith [b 0, b 1, b 2, sq_nonneg (m : ℝ)]

/-- Tests with support in the ball of radius `ρ`, moved by different points: spacelike. -/
theorem pts_far {s M : ℕ} {ρ : ℝ} (h : 4 * ρ < s) {f g : Test} (hf : ∀ x ∈ tsupport f, ∀ μ, |x μ| ≤ ρ) (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ| ≤ ρ)
    {y z : E4} (hy : y ∈ pts s M) (hz : z ∈ pts s M) (n : y ≠ z) : Spacelike (Deriv.tr y f) (Deriv.tr z g) := by
  obtain ⟨k, -, rfl⟩ := mem_image.1 hy
  obtain ⟨k', -, rfl⟩ := mem_image.1 hz
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra e; push_neg at e; exact n (by rw [show k = k' from funext e])
  have mv {f : Test} {y a : E4} (ha : a ∈ tsupport (Deriv.tr y f)) : a - y ∈ tsupport f :=
    map_mem_closure (f := fun z : E4 => z - y) (by fun_prop) ha fun z hz => by simpa using hz
  intro a ha b hb
  have a0 := abs_le.1 (hf _ (mv ha) 0)
  have b0 := abs_le.1 (hg _ (mv hb) 0)
  have a1 := abs_le.1 (hf _ (mv ha) i.succ)
  have b1 := abs_le.1 (hg _ (mv hb) i.succ)
  simp only [PiLp.sub_apply, pt_zero, pt_succ, sub_zero] at a0 b0 a1 b1
  push_cast at a1 b1
  have s0 : (0 : ℝ) ≤ s := by positivity
  have q : (a 0 - b 0) ^ 2 < (a i.succ - b i.succ) ^ 2 := by
    refine sq_lt_sq.2 (lt_of_le_of_lt (b := 2 * ρ) (abs_le.2 ⟨by linarith, by linarith⟩) ?_)
    rcases lt_or_gt_of_ne hi with c | c
    · have c' : (k i : ℝ) + 1 ≤ k' i := by exact_mod_cast c
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by nlinarith [mul_le_mul_of_nonneg_left c' s0]) (le_abs_self _)
    · have c' : (k' i : ℝ) + 1 ≤ k i := by exact_mod_cast c
      exact lt_of_lt_of_le (by nlinarith [mul_le_mul_of_nonneg_left c' s0]) (le_abs_self _)
  refine q.trans_le ?_
  exact single_le_sum (f := fun j : Fin 3 => (a - b) j.succ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

end Recon.Vac.WN
