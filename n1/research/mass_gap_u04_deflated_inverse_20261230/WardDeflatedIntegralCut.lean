import XuGap.WardDeflatedDiscard

/-!
# An ordinary slot deletion is a feasible fractional deletion
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def picked (u : Finset I) (i : I) : ℝ := if i ∈ u then 1 else 0

theorem fits_picked {u : Finset I} {k : ℕ} (hu : u.card ≤ k) : Fits (picked u) k := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · unfold picked; split <;> norm_num
  · unfold picked; split <;> norm_num
  unfold picked
  rw [← Finset.sum_filter]
  simpa using hu

theorem picked_spare (u : Finset I) : remaining x (picked u) = spare x u := by
  have he : Finset.univ.filter (fun i => i ∉ u) = uᶜ := by ext; simp
  rw [spare,← he,Finset.sum_filter,remaining]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ u <;> simp [picked,h]

theorem level_bounds (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    totalThrough x (k+1) ≤ totalThrough x k * residual x k ∧
    totalThrough x k * residual x k ≤ totalThrough x (k+1) * ((k:ℝ)+1) := by
  refine ⟨?_, lower_step x hx k fun _ hu => residual_le x hu⟩
  obtain ⟨u,hu,he⟩ := minimize x k
  rw [← he,← picked_spare]
  exact upper_step x hx (fits_picked hu)

#print axioms XuGap.WardDeflated.picked
#print axioms XuGap.WardDeflated.fits_picked
#print axioms XuGap.WardDeflated.picked_spare
#print axioms XuGap.WardDeflated.level_bounds

end XuGap.WardDeflated
