import Guarded.Selections

/-! Add one finite branch choice to every term of a series. Project finite selections to the unsplit labels before using the uniform total variation bound. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {I Y J Seed T Ω : Type} [Fintype Y] {n : I → ℕ}
    (blocked : Seed → Finset T) (g : ∀ i : I, Fin (n i) → Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
    (f : I → Y → ℂ) {B : ℝ}
    (bd : ∀ v : Finset I, (∑ i ∈ v, ∑ y, ‖f i y‖) ≤ B)

abbrev choices := Σ i, picks (g i)

def piece (u : choices g) (y : Y) := part blocked (g u.1) inner rare x (f u.1 y) u.2

include hi hr inside bd in
theorem choices_price (v : Finset (choices g)) :
    (∑ u ∈ v, ∑ y, ‖piece blocked g inner rare x f u y‖) ≤ B := by
  classical
  let s := v.image Sigma.fst
  have sub : v ⊆ s.sigma (fun i => (Finset.univ : Finset (picks (g i)))) :=
    fun u hu => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hu,Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
  rw [Finset.sum_sigma]
  refine le_trans ?_ (bd s)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [piece,isometry blocked (g i) inner rare x hi hr inside,le_refl]

include hi hr inside bd in
theorem choices_sum (y : Y) :
    HasSum (fun u : choices g => piece blocked g inner rare x f u y) (∑' i, f i y) := by
  have h : Summable (fun u : choices g => piece blocked g inner rare x f u y) := by
    refine Summable.of_norm (summable_of_sum_le (c := B) (fun _ => norm_nonneg _) (fun v => ?_))
    refine le_trans ?_ (choices_price blocked g inner rare x hi hr inside f bd v)
    exact Finset.sum_le_sum fun u _ =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ y)
  rw [h.hasSum_iff,h.tsum_sigma]
  exact tsum_congr fun i => by
    rw [tsum_fintype]
    exact join blocked (g i) inner rare x inside (f i y)

end
end XuGap.Guarded
#print axioms XuGap.Guarded.choices
#print axioms XuGap.Guarded.piece
#print axioms XuGap.Guarded.choices_price
#print axioms XuGap.Guarded.choices_sum
