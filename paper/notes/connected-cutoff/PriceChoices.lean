import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-! # One active address per compulsory inventory -/
set_option maxHeartbeats 550000
namespace Paper.Occupied
open scoped Classical
noncomputable section

/-- A sum over sets of addresses with pairwise distinct inventories
and a prescribed image factors into independent sums over the fibers. -/
theorem priceChoices {I J R : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [CommSemiring R]
    (Y : I → J) (P : I → Prop) [DecidablePred P] (D : Finset J) (u : I → R) :
    (∏ j ∈ D, ∑ i : {i : I // P i ∧ Y i = j}, u i.val) =
      ∑ S : Finset I, if (∀ i ∈ S, P i) ∧ S.image Y = D ∧ Set.InjOn Y (S : Set I)
        then ∏ i ∈ S, u i else 0 := by
  let A (j : D) := {i : I // P i ∧ Y i = j.val}
  let E (t : ∀ j : D, A j) : D → I := fun j => (t j).val
  have hE (t : ∀ j : D, A j) (j : D) : Y (E t j) = j.val := (t j).property.2
  have hI (t : ∀ j : D, A j) : Function.Injective (E t) :=
    fun j k h => Subtype.ext ((hE t j).symm.trans ((congrArg Y h).trans (hE t k)))
  rw [← Finset.prod_attach,← Finset.sum_filter]
  change (∏ j : D, ∑ i : A j, u i.val) = _
  rw [Fintype.prod_sum]
  refine Finset.sum_bij (fun t _ => Finset.univ.image (E t)) ?_ ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact (t j).property.1
    · ext j
      simp only [Finset.image_image,Finset.mem_image,Function.comp_apply,hE,
        Finset.mem_univ,true_and]
      exact ⟨fun ⟨k,hk⟩ => hk ▸ k.property,fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
    intro i hi k hk he
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hk
    rw [hE,hE] at he
    exact congrArg (E t) (Subtype.ext he)
  · intro t _ t' _ he
    funext j
    apply Subtype.ext
    have hj : E t j ∈ Finset.univ.image (E t') :=
      he ▸ Finset.mem_image_of_mem (E t) (Finset.mem_univ j)
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hj
    have hkj : k = j := Subtype.ext ((hE t' k).symm.trans ((congrArg Y hk).trans (hE t j)))
    subst k
    exact hk.symm
  · intro S hs
    obtain ⟨_,hp,he,hi⟩ := Finset.mem_filter.mp hs
    have hex (j : D) : ∃ i ∈ S, Y i = j.val := Finset.mem_image.mp (he.symm ▸ j.property)
    choose w hw hy using hex
    let t : ∀ j : D, A j := fun j => ⟨w j,hp _ (hw j),hy j⟩
    refine ⟨t,Finset.mem_univ _,?_⟩
    ext i
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact hw j
    intro h
    let j : D := ⟨Y i,he ▸ Finset.mem_image_of_mem Y h⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hi (hw j) h (hy j)⟩
  intro t _
  rw [Finset.prod_image (hI t).injOn]

end
end Paper.Occupied
