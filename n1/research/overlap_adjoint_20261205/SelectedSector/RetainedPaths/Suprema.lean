import RetainedPaths.RetainedSum

/-! Take the supremum of each weighted output separately. No maximizing field is required, and the empty space of fields has zero cost. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
variable {Ω Y : Type}

theorem sum_sup (f : Y → Ω → ℝ) (hf : ∀ j x, 0 ≤ f j x)
    (v : Finset Y) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x : Y → Ω, ∑ j ∈ v, f j (x j) ≤ M) :
    ∑ j ∈ v, (⨆ x, f j x) ≤ M := by
  classical
  induction v using Finset.induction_on generalizing M with
  | empty => simpa using hm
  | @insert i v hi ih =>
    rw [Finset.sum_insert hi]
    have lo (g : Y → Ω) : ∑ j ∈ v, f j (g j) ≤ M := by
      have h := hb g
      rw [Finset.sum_insert hi] at h
      exact (le_add_of_nonneg_left (hf _ _)).trans h
    apply add_le_of_le_sub_right
    apply Real.iSup_le _ (sub_nonneg.mpr (ih hm lo))
    intro x
    rw [le_sub_iff_add_le',← le_sub_iff_add_le]
    have u (g : Y → Ω) : ∑ j ∈ v, f j (g j) ≤ M - f i x := by
      have t := hb (Function.update g i x)
      rw [Finset.sum_insert hi,Function.update_self] at t
      refine le_sub_iff_add_le'.mpr ?_
      rw [Finset.sum_congr (s₁ := v) (s₂ := v) rfl
        (fun j hj => show f j (g j) = f j (Function.update g i x j) from by
          rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])]
      exact t
    exact ih ((Finset.sum_nonneg (fun j _ => hf j x)).trans (u (fun _ => x))) u

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.sum_sup
