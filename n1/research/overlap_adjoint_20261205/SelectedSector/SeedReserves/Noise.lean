import SeedReserves.Fine

/-! The actual noise remains quadratic even on the strongest branch. A medium coarse row retains the reserve for all four of its incident flags. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualOwnerFineAbsorption851
  ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d : ℝ}
variable (h : Floor X f W c a b d)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
include h in
theorem quadratic {v : ℝ} (hv : W*X.t ≤ v) :
    3*c*X.t^2 + (if 2*(W*X.t) < v then d*X.t*v else 0)
      + (if u < v then a*X.t*u else 0) ≤ X.κ*v^2/4 := by
  have ht := h.time
  have hk := h.strength
  have hn := h.noise
  have hv' := (mul_pos hn ht).trans_le hv
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hn ht).le hv 2) hk
  have h₁ : 3*c*X.t^2 ≤ X.κ*v^2/16 := by
    linarith only [e,mul_le_mul_of_nonneg_right h.noiseSeed (sq_nonneg X.t)]
  have h₂ : (if 2*(W*X.t) < v then d*X.t*v else 0) ≤ X.κ*v^2/8 := by
    split
    · have e' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.noisePay ht.le) hv'.le
      linarith only [e',mul_le_mul_of_nonneg_left hv (mul_nonneg hk hv'.le)]
    positivity
  have h₃ : (if u < v then a*X.t*u else 0) ≤ X.κ*v^2/16 := by
    split
    · next hu =>
      have e' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.noiseExtra ht.le) hv'.le
      linarith only [e',mul_le_mul_of_nonneg_left hv (mul_nonneg hk hv'.le),
        mul_le_mul_of_nonneg_left hu.le (mul_pos h.very ht).le]
    positivity
  linarith only [h₁,h₂,h₃]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] [NeZero m] in
include h in
theorem noise (hs : 2*(W*X.t) ≤ u) (i : B) :
    (if W*X.t ≤ chord (X.noiseGroup i) then 3*c*X.t^2 else 0) +
      (if 2*(W*X.t) < chord (X.noiseGroup i) then d*X.t*chord (X.noiseGroup i) else 0) +
      (if u < chord (X.noiseGroup i) then a*X.t*u else 0) ≤ noiseReserve X W i := by
  unfold noiseReserve
  by_cases hx : W*X.t ≤ chord (X.noiseGroup i)
  · rw [if_pos hx,if_pos hx]
    exact quadratic X h hx
  have hn := mul_pos h.noise h.time
  have h₁ : ¬2*(W*X.t) < chord (X.noiseGroup i) := by linarith
  have h₂ : ¬u < chord (X.noiseGroup i) := by linarith
  simp only [if_neg hx,if_neg h₁,if_neg h₂,add_zero,le_refl]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero n] in
include h in
theorem medium (δ : ℝ) (i : C) :
    (if X.tc < chord (X.coarseGroup i) ∧ chord (X.coarseGroup i) ≤ δ then
        12*c*X.t^2 else 0) ≤ mediumReserve X δ i := by
  unfold mediumReserve
  split
  · next hq =>
    have h₁ := pow_le_pow_left₀ (half_pos h.time).le h.compare 2
    have h₂ := mul_le_mul_of_nonneg_left hq.1.le ((half_pos h.time).le.trans h.compare)
    linarith only [mul_le_mul_of_nonneg_right h.flagSeed (sq_nonneg X.t),
      mul_le_mul_of_nonneg_left h₁ h.coarse,mul_le_mul_of_nonneg_left h₂ h.coarse]
  exact le_rfl

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.quadratic
#print axioms XuGap.SeedReserves.noise
#print axioms XuGap.SeedReserves.medium
