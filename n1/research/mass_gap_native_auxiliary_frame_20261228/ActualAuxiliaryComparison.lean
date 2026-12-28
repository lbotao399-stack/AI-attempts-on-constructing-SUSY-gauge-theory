import Mathlib
noncomputable section
namespace XuGap.ActualAuxiliaryComparison

theorem step_budget (c T T' B e e' : ℝ)
    (hc : 0 < c) (hT : 2 ≤ c*T) (hgrow : 2*T ≤ T')
    (hB : B ≤ Real.exp (c*T/8)) (hB0 : 0 ≤ B)
    (he' : e' ≤ 2 * Real.exp (-c*T'/2))
    (he : e ≤ B * (e' + Real.exp (-c*T))) :
    e ≤ 2 * Real.exp (-c*T/2) := by
  have hg : -c*T'/2 ≤ -c*T := by nlinarith [mul_le_mul_of_nonneg_left hgrow hc.le]
  have h1 : e' + Real.exp (-c*T) ≤ 3 * Real.exp (-c*T) := by
    linarith [Real.exp_le_exp.mpr hg]
  have h2 : e ≤ Real.exp (c*T/8) * (3 * Real.exp (-c*T)) :=
    he.trans ((mul_le_mul_of_nonneg_left h1 hB0).trans
      (mul_le_mul_of_nonneg_right hB (by positivity)))
  have h3 : 3 ≤ 2 * Real.exp (3*c*T/8) := by
    have h := Real.add_one_le_exp (3*c*T/8)
    linarith
  calc
    e ≤ Real.exp (c*T/8) * (3 * Real.exp (-c*T)) := h2
    _ = 3 * Real.exp (-(7*c*T)/8) := by
      rw [← mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (2 * Real.exp (3*c*T/8)) * Real.exp (-(7*c*T)/8) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 2 * Real.exp (-c*T/2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem terminal_budget (c : ℝ) (T B e : ℕ → ℝ) (N : ℕ)
    (hc : 0 < c) (hT : ∀ s ≤ N, 2 ≤ c*T s)
    (hgrow : ∀ s < N, 2*T s ≤ T (s+1))
    (hB : ∀ s < N, B s ≤ Real.exp (c*T s/8))
    (hB0 : ∀ s < N, 0 ≤ B s)
    (hstep : ∀ s < N, e s ≤ B s * (e (s+1) + Real.exp (-c*T s)))
    (hend : e N ≤ 2 * Real.exp (-c*T N/2)) :
    ∀ s ≤ N, e s ≤ 2 * Real.exp (-c*T s/2) := by
  intro s hs
  induction h : N-s generalizing s with
  | zero =>
    have hEq : s=N := by omega
    simpa [hEq] using hend
  | succ n ih =>
    have hsN : s < N := by omega
    have hs' : s+1 ≤ N := by omega
    have hf := ih (s+1) hs' (by omega)
    exact step_budget c (T s) (T (s+1)) (B s) (e s) (e (s+1)) hc
      (hT s hs) (hgrow s hsN) (hB s hsN) (hB0 s hsN) hf (hstep s hsN)

#print axioms XuGap.ActualAuxiliaryComparison.step_budget
#print axioms XuGap.ActualAuxiliaryComparison.terminal_budget
end XuGap.ActualAuxiliaryComparison
