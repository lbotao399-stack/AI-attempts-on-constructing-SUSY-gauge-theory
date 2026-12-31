import PhysicalWindows.Scalar
import PhysicalWindows.Curved

/-! The same linear combination, restricted to selected parents, agrees on active columns and has no greater square cost. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open Matrix
variable {x : Coordinate n} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
variable [Fintype F] {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {a : F → Coordinate n} {R : ℕ} {A D t : ℝ} {w : F → ℝ}
variable {read : F → Finset (Link n)} {live fixed : Finset (Link n)}
    {offset : Coordinate n → ℝ}

omit [Fintype F] in
theorem sub_sum (s : Finset F) (f : F → ℝ) :
    ∑ j ∈ neighborhood R (a ∘ (Subtype.val : s → F)) x, f j.val =
      ∑ j ∈ s, if ActualNativeFaceSelectorBall851.nativeSupDist
        (ActualStoredFaceSelectorPrice851.anchor x.1.1)
        (ActualStoredFaceSelectorPrice851.anchor (a j).1.1) ≤ R then f j else 0 := by
  rw [neighborhood,Finset.sum_filter,← Finset.sum_coe_sort s]
  rfl

theorem selected_combine (support : possible V read)
    {z : Coordinate n} (hz : z ∈ activeSet live) :
    combine (keep live read V) (a ∘ Subtype.val) R x (w ∘ Subtype.val) z = combine V a R x w z := by
  simp only [combine,Function.comp_apply,keep]
  rw [sub_sum (a := a) (parents live read) (fun j => w j * V.L j z),
    neighborhood, Finset.sum_filter]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have q := support j z (fun e => hj (selected.mpr ⟨z.1,e,(Finset.mem_product.mp hz).1⟩))
  simp [q]

theorem sub_cost (s : Finset F) :
    (∑ j ∈ neighborhood R (a ∘ (Subtype.val : s → F)) x, (w j.val)^2) ≤
      ∑ j ∈ neighborhood R a x, (w j)^2 := by
  rw [sub_sum (a := a) s (fun j => (w j)^2), neighborhood, Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => ite_nonneg (sq_nonneg _) le_rfl)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.sub_sum
#print axioms XuGap.PhysicalWindows.selected_combine
#print axioms XuGap.PhysicalWindows.sub_cost
