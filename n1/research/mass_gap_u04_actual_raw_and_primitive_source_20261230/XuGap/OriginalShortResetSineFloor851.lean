import XuGap.OriginalShortResetSineMesh851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
/-- The literal per-period squared curl of the original gauge sine
field, not a symbolic assumption of response positivity. -/
theorem originalShortPhysicalGaugeCurlFloor851 (Q k : ℕ) (hQ : 2<Q) (hk : 0<k) :
    let q : ℝ := 2*Real.pi/(Q:ℝ)
    (2/Real.pi^2) ≤ ((∑ j ∈ Finset.range (k*Q),
      (2*Real.sin (q/2)/q * Real.cos (q*((j:ℝ)+1/2)))^2)/((k*Q:ℕ):ℝ)) := by
  dsimp only
  let q : ℝ := 2*Real.pi/(Q:ℝ)
  have hQ' : (2:ℝ)<Q := by exact_mod_cast hQ
  have hq : 0<q := by dsimp [q]; positivity
  have hqπ : q<Real.pi := by
    dsimp [q]; apply (div_lt_iff₀ (by linarith : (0:ℝ)<Q)).2
    nlinarith [Real.pi_pos]
  change 2/Real.pi^2 ≤ ((∑ j ∈ Finset.range (k*Q),
      (2*Real.sin (q/2)/q * Real.cos (q*((j:ℝ)+1/2)))^2)/((k*Q:ℕ):ℝ))
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  have hsum := originalShortPhysicalGaugeMesh851 Q k hQ
  change (∑ j ∈ Finset.range (k*Q), Real.cos (q*((j:ℝ)+1/2))^2) = ((k*Q:ℕ):ℝ)/2 at hsum
  rw [hsum]
  have hn : (0:ℝ)<((k*Q:ℕ):ℝ) := by exact_mod_cast (Nat.mul_pos hk (by omega : 0<Q))
  rw [show (2*Real.sin (q/2)/q)^2 * (((k*Q:ℕ):ℝ)/2) / ((k*Q:ℕ):ℝ) =
      (2*Real.sin (q/2)/q)^2/2 by field_simp; ring]
  have hsin := Real.mul_le_sin (x:=q/2) (by positivity) (by linarith)
  have hbound : 2/Real.pi ≤ 2*Real.sin (q/2)/q := by
    apply (le_div_iff₀ hq).2
    calc
      _ = 2*(2/Real.pi*(q/2)) := by ring
      _ ≤ _ := by linarith
  have hsquare : (2/Real.pi)^2 ≤ (2*Real.sin (q/2)/q)^2 := by
    apply pow_le_pow_left₀ (by positivity) hbound
  calc
    _ = (2/Real.pi)^2/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsquare (by norm_num)

#print axioms originalShortPhysicalGaugeCurlFloor851
end
end XuGap.NativeSchwartz
