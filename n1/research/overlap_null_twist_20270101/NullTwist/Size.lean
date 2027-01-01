import NullTwist.Dual
import NullTwist.Sites

/-! A fixed rank-one perturbation at all sufficiently fine cutoffs. The original coefficient bound holds for every exponent and uniformly in the period. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable (tr : Trajectory)

def perturb : Fam := fun _ N =>
  if tr.a N ≤ 1 then Finsupp.single [] invisible else 0

theorem high_coeff {l : List Factor} (h : 6 < wordWeight l) : coeff l invisible = 0 := by
  have q : rawDim 6 ≤ LinearMap.ker (coeffL l) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,_,p,rfl⟩
    have ne : v ≠ l := fun e => (not_le.mpr h) (e ▸ p)
    exact (coeff_word l v).trans (if_neg ne)
  exact q invisible_dim.1

theorem perturb_lower {n : ℕ} (hn : 6 ≤ n) (i N : ℕ) (γ : List (Fin 4)) :
    perturb tr i N γ ∈ polyDim (n - 2 * γ.length) := by
  unfold perturb
  split
  · by_cases H : γ = []
    · subst γ; simpa using LatticeGap.polyDim_mono hn invisible_dim
    · rw [Finsupp.single_eq_of_ne (Ne.symm H)]
      exact zero_mem _
  · exact zero_mem _

theorem perturb_good {n : ℕ} (hn : 6 ≤ n) : OneMap.Good tr n (perturb tr) := by
  refine ⟨perturb_lower tr hn, fun γ l ε he => ⟨‖coeff l invisible‖, fun i N => ?_⟩⟩
  by_cases u : tr.a N ≤ 1 ∧ γ = []
  · obtain ⟨ha,rfl⟩ := u
    rw [perturb,if_pos ha,Finsupp.single_eq_same]
    by_cases b : wordWeight l ≤ 6
    · apply le_mul_of_one_le_right (norm_nonneg _)
      have t : (wordWeight l : ℝ) ≤ n := by exact_mod_cast b.trans hn
      rw [← Real.rpow_zero (tr.a N)]
      apply Real.rpow_le_rpow_of_exponent_ge (tr.a_pos _) ha
      simp only [List.length_nil,Nat.cast_zero,mul_zero,sub_zero]
      linarith
    · rw [high_coeff (Nat.lt_of_not_ge b),norm_zero, zero_mul]
  · have z : perturb tr i N γ = 0 := by
      rw [perturb]
      split
      · rename_i e
        exact Finsupp.single_eq_of_ne (Ne.symm (fun h => u ⟨e,h⟩))
      · rfl
    rw [z,show coeff l 0 = 0 from map_zero (coeffL l),norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (tr.a_pos _).le _)

end NullTwist

#print axioms NullTwist.high_coeff
#print axioms NullTwist.perturb_lower
#print axioms NullTwist.perturb_good
