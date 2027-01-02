import PhysicalWindows.Projection

/-! Sum over coarse shells with the actual fine and color multiplicity. Wrapping of a ball can only reduce the number of distinct anchors. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

def shell (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (x : Site m) (b : ℕ) :=
  Finset.univ.filter (fun i : Coordinate (l*m) => nativeSupDist x (cell l m o i) = b)

theorem shell_size (x : Site m) (b : ℕ) :
    (shell l m o x b).card ≤ (2*b+1)^4 * (l^4*4*3) := by
  let fc := (Finset.univ : Finset ((Site l × Fin 4) × Fin 3))
  have sub : (shell l m o x b).map (encode l m o) ⊆ (actualSiteBall b x) ×ˢ fc := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_product.mpr ⟨distInBall _ _ _ (le_of_eq (Finset.mem_filter.mp hj).2),
      Finset.mem_univ _⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_map,Finset.card_product] at h
  have e : fc.card = l^4*4*3 := by
    rw [Finset.card_univ,Fintype.card_prod,Guarded.directions,Fintype.card_fin]
  rw [e] at h
  exact h.trans (Nat.mul_le_mul_right _ (ballCard b x))

theorem shells (x : Site m) (f : ℕ → ℝ) :
    let d := fun i => nativeSupDist x (cell l m o i)
    (∑ i, f (d i)) = ∑ b ∈ Finset.univ.image d, ((shell l m o x b).card:ℝ)*f b := by
  intro d
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ i ∈ Finset.univ, d i ∈ Finset.univ.image d from
      fun i h => Finset.mem_image_of_mem d h) (fun i => f (d i))]
  apply Finset.sum_congr rfl
  intro b _
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hi => congrArg f (Finset.mem_filter.mp hi).2

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.shell
#print axioms XuGap.PhysicalWindows.shell_size
#print axioms XuGap.PhysicalWindows.shells
