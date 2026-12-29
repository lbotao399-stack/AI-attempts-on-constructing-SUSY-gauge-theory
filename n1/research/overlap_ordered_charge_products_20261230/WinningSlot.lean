import SlotPattern
import MarginSlide
import SlotCost

/-!
# One exchange at a maximal radius

In the last exchange no polynomial cost in the previous radius is
charged. This distinction preserves the exact exponent of the rate.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}

theorem win_step (h : Inputs T p R g) (a : Layout T g A G w σ S)
    (ne : S.Nonempty) (move : Tendsto (fun i => σ i j) f atTop)
    (sub : s ⊆ S) (hj : j ∈ s) :
    Stage (graph T) f (target p R S ne σ) T.Ω A G w σ s j := by
  let F := f ⊓ 𝓟 (wins σ s j)
  let n := fun i => σ i j
  have go : Tendsto n F atTop := move.mono_left inf_le_left
  obtain ⟨q, ha, hg⟩ := a.moving j (sub hj)
  have he : A j - G j = diffRow T g q n := by rw [ha,hg]; rfl
  by_cases other : ∃ y ∈ s, y ≠ j
  · obtain ⟨y, hy, diff⟩ := other
    refine ⟨fun i => scale p (previous R (n i)), alphabet T (pool F R g n), ?_, ?_⟩
    · rw [he]
      exact row_step h q (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (pay h.schedule ne sub hy diff move) (pool_growth h) (pool_slide h q go)
    · refine a.safe h sub Set.subset_union_left ?_
      exact fun z hz d => Or.inr ⟨fun i => σ i z, smaller h.schedule hz d, rfl⟩
  refine ⟨fun _ => 1, alphabet T (fixed I), ?_, ?_⟩
  · rw [he]
    refine row_step h q (Eventually.of_forall fun _ => zero_le_one) ?_
      (fixed_growth h.rules) (fixed_slide h q go)
    intro m
    exact Eventually.of_forall fun i => by
      rw [one_pow, one_mul]
      exact error_le h.schedule ne (sub hj) i
  exact a.safe h sub Set.Subset.rfl fun z hz d => (other ⟨z,hz,d⟩).elim

#print axioms LocalCharge.win_step
end LocalCharge
