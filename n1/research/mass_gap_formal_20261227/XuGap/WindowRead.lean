import XuGap.TrialProjection

/-!
# Site-window restriction in the original four-spin basis

Only plus slots enter. The codomain keeps both spin coordinates
and all three colours at each site of the window.
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n]

abbrev WindowSlot (B : Finset (BoxSite n)) := (↥B × Fin 3) × Fin 2

def windowSlot (B : Finset (BoxSite n)) (j : WindowSlot B) :=
  lineIndex (plusLabel j.1.1.val j.1.2) j.2

omit [NeZero n] in
theorem windowSlot_injective (B : Finset (BoxSite n)) : Function.Injective (windowSlot B) := by
  rintro ⟨⟨x,a⟩,i⟩ ⟨⟨y,b⟩,j⟩ he
  simp [windowSlot,lineIndex,plusLabel] at he
  rcases he with ⟨⟨hxy,rfl⟩,rfl⟩
  rw [Subtype.ext hxy]

def windowRead (B : Finset (BoxSite n)) :
    SpinSpace (FullSlot n) →ₗ[ℂ] SpinSpace (WindowSlot B) where
  toFun v := (EuclideanSpace.equiv _ ℂ).symm (fun j => v (windowSlot B j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem windowRead_norm (B : Finset (BoxSite n)) (v : SpinSpace (FullSlot n)) :
    ‖windowRead B v‖^2 = ∑ j, ‖v (windowSlot B j)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem windowRead_contract (B : Finset (BoxSite n)) (v : SpinSpace (FullSlot n)) :
    ‖windowRead B v‖ ≤ ‖v‖ := by
  have he : ‖windowRead B v‖^2 ≤ ‖v‖^2 := by
    rw [windowRead_norm, PiLp.norm_sq_eq_of_L2]
    have hi : Set.InjOn (windowSlot B) (↑(univ : Finset (WindowSlot B))) :=
      (windowSlot_injective B).injOn
    rw [← sum_image (f := fun j => ‖v j‖^2) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  nlinarith [norm_nonneg v]

end XuGap

#print axioms XuGap.windowSlot_injective
#print axioms XuGap.windowRead_norm
#print axioms XuGap.windowRead_contract
