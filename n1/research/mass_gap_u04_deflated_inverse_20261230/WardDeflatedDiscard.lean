import XuGap.WardDeflatedLower

/-!
# The best residual trace after removing at most k slots
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def spare (u : Finset I) := 1 + ∑ i ∈ uᶜ, x i

def cut (I : Type*) [Fintype I] (k : ℕ) := Finset.univ.filter fun u : Finset I => u.card ≤ k

theorem cut_ne (I : Type*) [Fintype I] (k : ℕ) : (cut I k).Nonempty :=
  ⟨∅, by simp [cut]⟩

def residual (k : ℕ) := (cut I k).inf' (cut_ne I k) (spare x)

theorem residual_le {u : Finset I} {k : ℕ} (hu : u.card ≤ k) :
    residual x k ≤ spare x u :=
  Finset.inf'_le (spare x) (show u ∈ cut I k from Finset.mem_filter.mpr ⟨Finset.mem_univ u,hu⟩)

theorem minimize (k : ℕ) :
    ∃ u : Finset I, u.card ≤ k ∧ spare x u = residual x k := by
  obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_inf' (cut_ne I k) (spare x)
  exact ⟨u,(Finset.mem_filter.mp hu).2,he.symm⟩

theorem residual_one (hx : ∀ i, 0 ≤ x i) (k : ℕ) : 1 ≤ residual x k := by
  obtain ⟨u,_,h⟩ := minimize x k
  rw [← h,spare]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hx i)

theorem residual_nn (hx : ∀ i, 0 ≤ x i) (k : ℕ) : 0 ≤ residual x k :=
  zero_le_one.trans (residual_one x hx k)

theorem residual_anti : Antitone (residual x) := by
  intro j k hj
  obtain ⟨u,hu,he⟩ := minimize x j
  exact (residual_le x (hu.trans hj)).trans_eq he

#print axioms XuGap.WardDeflated.spare
#print axioms XuGap.WardDeflated.cut
#print axioms XuGap.WardDeflated.cut_ne
#print axioms XuGap.WardDeflated.residual
#print axioms XuGap.WardDeflated.residual_le
#print axioms XuGap.WardDeflated.minimize
#print axioms XuGap.WardDeflated.residual_one
#print axioms XuGap.WardDeflated.residual_nn
#print axioms XuGap.WardDeflated.residual_anti

end XuGap.WardDeflated
