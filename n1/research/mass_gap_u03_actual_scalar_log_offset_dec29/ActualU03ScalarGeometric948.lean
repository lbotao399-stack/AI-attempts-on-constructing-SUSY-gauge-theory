import XuGap.ActualU03ScalarTransport948

/-! The actual spacing trajectory n_s(i)=n_0(i)L^s fixes the volume
factor L^4. Summing scalar-offset prices across all levels requires
the geometric fine-volume bound, not a sum of level counts. -/
noncomputable section
namespace XuGap.ActualU03ScalarGeometric948
open scoped BigOperators
open XuGap.ActualU03ScalarTransport948

theorem geometric_volume (V L : ℝ) (hV : 0≤V) (hL : 1<L) :
    ∀ N:ℕ, (∑ j∈Finset.range N,V*L^j) ≤ V*L^N/(L-1) := by
  intro N
  induction N with
  | zero => simp; exact div_nonneg hV (by linarith)
  | succ N ih =>
    rw [Finset.sum_range_succ,pow_succ]
    calc
      _ ≤ V*L^N/(L-1)+V*L^N := add_le_add_right ih _
      _ = _ := by field_simp [show L-1≠0 by linarith]; ring

theorem actual_offset_all_scales (u w : ℕ→ℝ) (V₀ L : ℝ)
    (hV : 0≤V₀) (hL : 1<L) (hw : ∀ j,0≤w j)
    (hmono : Monotone w) (hstep : ∀ j, |u (j+1)-u j|≤w (j+1)*(V₀*L^j)) :
    ∀ N:ℕ, |u N-u 0|≤w N*(V₀*L^N)/(L-1) := by
  intro N
  have ht := offset_telescope u (fun j=>w (j+1)*(V₀*L^j)) hstep N
  calc
    _ ≤ ∑ j∈Finset.range N,w (j+1)*(V₀*L^j) := ht
    _ ≤ ∑ j∈Finset.range N,w N*(V₀*L^j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) (by positivity)
    _ = w N*(∑ j∈Finset.range N,V₀*L^j) := (Finset.mul_sum _ _ _).symm
    _ ≤ w N*(V₀*L^N/(L-1)) := mul_le_mul_of_nonneg_left (geometric_volume V₀ L hV hL N) (hw N)
    _ = _ := by ring

end XuGap.ActualU03ScalarGeometric948
end

#print axioms XuGap.ActualU03ScalarGeometric948.geometric_volume
#print axioms XuGap.ActualU03ScalarGeometric948.actual_offset_all_scales
