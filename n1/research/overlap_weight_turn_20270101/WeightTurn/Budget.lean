import WeightTurn.Bare

/-! Promoting a homogeneous estimate to a larger filtration window. The factor accounting for the coarse lattice spacing is uniform in both indices. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

variable {tr : Trajectory} {m n : ℕ} {F : Fam}

theorem promote (h : OneMap.Good tr m F) (b : m ≤ n) : OneMap.Good tr n F := by
  refine ⟨fun i N γ => OneMap.polyDim_mono (Nat.sub_le_sub_right b _) (h.1 i N γ), ?_⟩
  intro γ l ε he
  obtain ⟨C,c⟩ := h.2 γ l ε he
  obtain ⟨B,u⟩ := tr.a_lim.bddAbove_range
  let p : ℝ := ((n:ℝ) - m) / 2
  have p0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr (by exact_mod_cast b)) (by norm_num)
  refine ⟨|C| * B^p, fun i N => (c i N).trans ?_⟩
  have ha := tr.a_pos N
  rw [show -ε - ((m:ℝ) - 2 * γ.length - wordWeight l) / 2 =
      p + (-ε - ((n:ℝ) - 2 * γ.length - wordWeight l) / 2) by unfold p; ring,
    Real.rpow_add ha, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (Real.rpow_le_rpow ha.le (u (Set.mem_range_self N)) p0)
    (Real.rpow_nonneg ha.le _) (abs_nonneg C)) (Real.rpow_nonneg ha.le _)

theorem zero_price (tr : Trajectory) (n : ℕ) : OneMap.Good tr n 0 := by
  obtain ⟨J,h⟩ := exists_lift
  simpa using isRen_fam (bare tr h) n 0 (zero_mem _)

theorem budget {J : ℕ → Label →ₗ[ℂ] Fam}
    (p : ∀ d V, PureWeight d V → OneMap.Good tr d (J d V)) :
    IsRen tr (combine J) := by
  intro n V v
  rw [combine_at J v]
  have i : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ n) →
      OneMap.Good tr n (∑ j ∈ s, J j (part j V)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact zero_price tr n
    | @insert a s e ih =>
      intro b
      rw [Finset.sum_insert e]
      exact (promote (p a _ (homogeneous_part a V)) (b _ (Finset.mem_insert_self _ _))).add
        (ih fun j hj => b _ (Finset.mem_insert_of_mem hj))
  exact i _ fun j hj => Nat.le_of_lt_succ (Finset.mem_range.mp hj)

end WeightTurn

#print axioms WeightTurn.promote
#print axioms WeightTurn.zero_price
#print axioms WeightTurn.budget
