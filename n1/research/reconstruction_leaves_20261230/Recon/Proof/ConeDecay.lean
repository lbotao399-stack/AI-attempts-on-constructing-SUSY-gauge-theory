import Recon.Stmt.Tube

/-! # The node `ConeDecay`

`-Re (phase z p) = Σ_j (η_j⁰ p_j⁰ - η_j · p_j)` with `η_j = Im (z_{j+1} - z_j)` in the open cone. -/

noncomputable section

open scoped Topology
open Filter Complex GoT GoT.Theory LatticeGap LatticeDag

namespace Recon

/-- The real part of the phase. -/
theorem phase_re {n : ℕ} (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin n → E4) :
    -(phase z p).re = ∑ j : Fin n, (p j 0 * (z j.succ 0 - z j.castSucc 0).im -
      ∑ s : Fin 3, p j s.succ * (z j.succ s.succ - z j.castSucc s.succ).im) := by
  rw [phase, I_mul_re, neg_neg, im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_im, im_ofReal_mul, im_sum]
  simp only [im_ofReal_mul]

/-- One momentum near the cone against one vector in the open cone. -/
theorem cone_pair (a : ℝ) (y : Fin 3 → ℝ) (C : ℝ) (p : E4) (hp : √(spaceSq p) ≤ p 0 + C) (hy : √(∑ s, y s ^ 2) < a) :
    (a - √(∑ s, y s ^ 2)) / 2 * ‖p‖ - (3 * |C| * (a - √(∑ s, y s ^ 2)) / 2 + √(∑ s, y s ^ 2) * |C|) ≤
      p 0 * a - ∑ s : Fin 3, p s.succ * y s := by
  have cs : ∑ s : Fin 3, p s.succ * y s ≤ √(spaceSq p) * √(∑ s, y s ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have q0 := Real.sqrt_nonneg (spaceSq p)
  have r0 := Real.sqrt_nonneg (∑ s, y s ^ 2)
  have sq := Real.sq_sqrt (show 0 ≤ spaceSq p from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have n : ‖p‖ ^ 2 = p 0 ^ 2 + spaceSq p := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [spaceSq]
  set q := √(spaceSq p)
  set r := √(∑ s, y s ^ 2)
  have hC := le_abs_self C
  have C0 := abs_nonneg C
  have m : ‖p‖ ≤ 2 * p 0 + 3 * |C| := by
    have h1 : ‖p‖ ≤ |p 0| + q := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [abs_nonneg (p 0), sq_abs (p 0), mul_nonneg (abs_nonneg (p 0)) q0]
    have h2 : |p 0| ≤ p 0 + 2 * |C| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  nlinarith [mul_le_mul_of_nonneg_left m (sub_pos.mpr hy).le, mul_le_mul_of_nonneg_left (hp.trans (add_le_add_left hC _)) r0]

/-- **The node `ConeDecay`.** -/
theorem coneDecay : ConeDecay := by
  intro n C z hz
  let a : Fin n → ℝ := fun j => (z j.succ 0 - z j.castSucc 0).im
  let y : Fin n → Fin 3 → ℝ := fun j s => (z j.succ s.succ - z j.castSucc s.succ).im
  have hy (j : Fin n) : √(∑ s, y j s ^ 2) < a j := by
    obtain ⟨h0, h1⟩ := hz j.castSucc j.succ (by simp)
    exact (Real.sqrt_lt' h0).mpr h1
  let d : Fin n → ℝ := fun j => (a j - √(∑ s, y j s ^ 2)) / 2
  have d0 (j : Fin n) : 0 < d j := half_pos (sub_pos.mpr (hy j))
  obtain ⟨c, hc, c0⟩ : ∃ c : ℝ, (∀ j, c ≤ d j) ∧ 0 < c :=
    ((eventually_all.mpr fun j => nhdsWithin_le_nhds (Iic_mem_nhds (d0 j))).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  let K : Fin n → ℝ := fun j => 3 * |C| * (a j - √(∑ s, y j s ^ 2)) / 2 + √(∑ s, y j s ^ 2) * |C|
  refine ⟨c, c0, ∑ j, K j, fun p hp => ?_⟩
  have low : ∑ j, (d j * ‖p j‖ - K j) ≤ -(phase z p).re := by
    rw [phase_re]
    exact Finset.sum_le_sum fun j _ => cone_pair (a j) (y j) C (p j) (hp j) (hy j)
  rw [Finset.sum_sub_distrib] at low
  have pos (j : Fin n) : 0 ≤ d j * ‖p j‖ := mul_nonneg (d0 j).le (norm_nonneg _)
  have top : ‖p‖ ≤ (∑ j, d j * ‖p j‖) / c := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => pos j) c0.le)).mpr fun j => ?_
    rw [le_div_iff₀' c0]
    exact (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)).trans
      (Finset.single_le_sum (f := fun j => d j * ‖p j‖) (fun j _ => pos j) (Finset.mem_univ j))
  rw [le_div_iff₀' c0] at top
  linarith

example : ConeDecay := coneDecay

end Recon
