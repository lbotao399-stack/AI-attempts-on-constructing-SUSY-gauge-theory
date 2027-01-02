import InteriorJets.FirstExit

/-! The complete ordered rare telescope costs twice the sum of its scalar rates in positive derivative orders. Its zeroth mass is at most one. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {n : ℕ} (f : Fin n → E → ℝ) (A : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ A i) (hv : ∀ i, f i x ∈ Set.Icc (0:ℝ) 1)
    (df : ∀ i, ContDiff ℝ K (f i))
    (bd : ∀ i k, k ≤ K → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ A i ^ k)

include ha hv df bd in
theorem exits (k : ℕ) (hk : k ≤ K) :
    (∑ i, ‖iteratedFDeriv ℝ k (fun z => share (fun j => f j z) i) x‖) ≤
      (2 * ∑ i, A i)^k := by
  induction n generalizing k with
  | zero =>
    simp
  | succ n ih =>
    by_cases k0 : k = 0
    · subst k
      simp only [norm_iteratedFDeriv_zero,pow_zero,
        Real.norm_of_nonneg (share_nonneg (fun j => f j x) hv _),telescope]
      exact sub_le_self _ (prod_unit (fun j => f j x) hv).1
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,mul_add,first]
    simp_rw [later]
    exact stop_bound x (f 0) (df 0) (bd 0)
      (fun (i : Fin n) z => share (fun j : Fin n => f j.succ z) i)
      (exit_smooth _ (fun i => df i.succ))
      (ih (fun i => f i.succ) (fun i => A i.succ) (fun i => ha i.succ)
        (fun i => hv i.succ) (fun i => df i.succ) (fun i => bd i.succ))
      _ k hk k0 (ha 0) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => ha _))
      (complement x (f 0) (df 0) (hv 0).1 (bd 0) k hk)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.exits
