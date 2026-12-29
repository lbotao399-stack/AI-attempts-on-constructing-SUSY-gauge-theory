import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
open Filter Topology Set
namespace XuGap.NativeSchwartz
theorem originalU05AnalyticJetZero851 (f : ℝ → ℂ)
    (ha : AnalyticOnNhd ℝ f univ) (hj : ∀ n : ℕ, iteratedDeriv n f 0 = 0) :
    ∀ x, f x = 0 := by
  classical
  obtain ⟨p,r,hp⟩ := ha 0 (mem_univ _)
  have hp0 (n : ℕ) : p n (fun _ => (1:ℝ)) = 0 := by
    have h := hj n
    rw [iteratedDeriv_eq_iteratedFDeriv,hp.iteratedFDeriv_eq_sum_of_completeSpace] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at h
    have hn : ((n.factorial:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [←Nat.cast_smul_eq_nsmul ℝ] at h
    exact (smul_eq_zero.mp h).resolve_left hn
  have hnear : ∀ᶠ x in 𝓝 (0:ℝ), f x = 0 := by
    filter_upwards [hp.eventually_hasSum_sub] with x hx
    have he (n : ℕ) : p n (fun _ : Fin n => x-(0:ℝ)) = 0 := by
      rw [show (fun _ : Fin n => x-(0:ℝ)) = fun i => (x-(0:ℝ)) • (1:ℝ) by funext i; simp,
        ContinuousMultilinearMap.map_smul_univ,hp0,smul_zero]
    exact hx.unique (by simpa only [he] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0))
  have hglobal := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (0:ℝ)) hnear
  exact fun x => hglobal (mem_univ x)
#print axioms originalU05AnalyticJetZero851
end XuGap.NativeSchwartz
