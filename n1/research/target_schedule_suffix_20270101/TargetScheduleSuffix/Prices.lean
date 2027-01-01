import TargetScheduleSuffix.LocalPrice

/-! Sum the nonuniform physical steps only to the depth being fitted. No extension of the cumulative estimates beyond the given history is needed. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
variable {n : ℕ} {v d : ℕ → ℝ}

theorem reserve (r : ℕ → ℝ) (w : ∀ i < n, 4 * d i ≤ r (i+1) - r i)
    (s : Fin (n+1)) : ∑ j ∈ Finset.range s.val, d j ≤ (r s.val - r 0) / 4 := by
  have k := Finset.sum_le_sum (s:=Finset.range s.val)
    (fun i hi => w i ((Finset.mem_range.mp hi).trans_le (by omega)))
  rw [Finset.sum_range_sub,← Finset.mul_sum] at k
  linarith

theorem reserve_ratio (r f : ℕ → ℝ)
    (h0 : f 0 ≤ 1) (nn : ∀ i, 0 ≤ f i)
    (w : ∀ i < n, 400 * d i / r (i+1) ≤ f i - f (i+1))
    (s : Fin (n+1)) : ∑ j ∈ Finset.range s.val, d j / r (j+1) ≤ 1 / 400 := by
  have k : ∑ j ∈ Finset.range s.val, 400 * (d j / r (j+1)) ≤
      ∑ j ∈ Finset.range s.val, ((-f (j+1)) - (-f j)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_div_assoc,neg_sub_neg]
    exact w i ((Finset.mem_range.mp hi).trans_le (by omega))
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun j => -f j)] at k
  linarith [nn s.val]

theorem prices (mono : Monotone v) (pos : 0 < v 0) (large : 60 ≤ scale (v 0))
    (nn : ∀ j, 0 ≤ d j)
    (ok : ∀ i < n, 400 * d i * scale (v (i+1)) ^ 32 ≤ v (i+1) - v i) :
    Price (k:=n) (rho:=fun i => radius (v i)) (d:=d) := by
  have a (i) : 0 < v i := pos.trans_le (mono (Nat.zero_le i))
  have b (i) : 60 ≤ scale (v i) := large.trans (scale_mono pos (mono (Nat.zero_le i)))
  have u (i) (hi : i < n) :=
    local_price (a i) (mono (Nat.le_succ i)) (b i) (nn i) (ok i hi)
  refine ⟨?_,?_,nn,reserve (d:=d) (fun i => radius (v i)) (fun i h => (u i h).1),
    reserve_ratio (d:=d) (fun i => radius (v i)) (fun j => 1/scale (v j)) ?_ ?_ (fun i h => (u i h).2)⟩
  · intro i
    have := a i
    have h : 0 < scale (v i) := by linarith [b i]
    unfold radius
    positivity
  · intro i j le
    have r := (radius_bounds (a i) (b i) (mono le)).1
    exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (mono le)) (by positivity)).trans r)
  · exact (div_le_iff₀ (by linarith : 0 < scale (v 0))).mpr (by linarith)
  · intro i
    exact div_nonneg zero_le_one (by linarith [b i])

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.reserve
#print axioms TargetScheduleSuffix.reserve_ratio
#print axioms TargetScheduleSuffix.prices
