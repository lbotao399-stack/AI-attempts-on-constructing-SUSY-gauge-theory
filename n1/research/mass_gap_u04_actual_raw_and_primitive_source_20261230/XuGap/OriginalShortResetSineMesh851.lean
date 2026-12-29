import Mathlib
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
/-- Exact finite test on the original periodic selected gauge mesh.
The telescoping sin identity avoids any infinite-volume approximation. -/
theorem originalShortSineMeshCosSum851 (n : ℕ) (q : ℝ)
    (hq : Real.sin q ≠ 0) (hper : Real.sin (2*q*n)=0) :
    (∑ j ∈ Finset.range n, Real.cos (2*q*((j:ℝ)+1/2))) = 0 := by
  have hstep (j : ℕ) :
      2 * Real.sin q * Real.cos (2*q*((j:ℝ)+1/2)) =
      Real.sin (2*q*((j:ℝ)+1)) - Real.sin (2*q*j) := by
    rw [show 2*q*((j:ℝ)+1)=2*q*((j:ℝ)+1/2)+q by ring,
      show 2*q*(j:ℝ)=2*q*((j:ℝ)+1/2)-q by ring]
    rw [Real.sin_add,Real.sin_sub]; ring
  have ht (m : ℕ) :
      (∑ j ∈ Finset.range m, (Real.sin (2*q*((j:ℝ)+1))-Real.sin (2*q*j))) =
        Real.sin (2*q*m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  have h : (2*Real.sin q) * (∑ j ∈ Finset.range n, Real.cos (2*q*((j:ℝ)+1/2)))=0 := by
    rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [ht,hper]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hq)

theorem originalShortSineMeshCosSquare851 (n : ℕ) (q : ℝ)
    (hq : Real.sin q ≠ 0) (hper : Real.sin (2*q*n)=0) :
    (∑ j ∈ Finset.range n, (Real.cos (q*((j:ℝ)+1/2)))^2) = (n:ℝ)/2 := by
  have hc:=originalShortSineMeshCosSum851 n q hq hper
  have he (j : ℕ) : (Real.cos (q*((j:ℝ)+1/2)))^2 =
      (1+Real.cos (2*q*((j:ℝ)+1/2)))/2 := by
    rw [show 2*q*((j:ℝ)+1/2)=2*(q*((j:ℝ)+1/2)) by ring,Real.cos_two_mul]
    ring
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_add_distrib,hc]
  simp

/-- Physical periodic q=2π/Q with the ACTUAL n=kQ mesh. The four-AP
spin test is different; this is only the original gauge momentum. -/
theorem originalShortPhysicalGaugeMesh851 (Q k : ℕ) (hQ : 2<Q) :
    (∑ j ∈ Finset.range (k*Q),
      (Real.cos ((2*Real.pi/(Q:ℝ))*((j:ℝ)+1/2)))^2) = (k*Q:ℕ)/2 := by
  have hQ' : (2:ℝ)<Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ)<Q := by linarith
  apply originalShortSineMeshCosSquare851
  · apply ne_of_gt; apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ hQ0).2; nlinarith [Real.pi_pos]
  · have he : 2*(2*Real.pi/(Q:ℝ))*((k*Q:ℕ):ℝ) = ((4*k:ℕ):ℝ)*Real.pi := by
      push_cast; field_simp; ring
    rw [he,Real.sin_nat_mul_pi]

#print axioms originalShortSineMeshCosSum851
#print axioms originalShortSineMeshCosSquare851
#print axioms originalShortPhysicalGaugeMesh851
end
end XuGap.NativeSchwartz
