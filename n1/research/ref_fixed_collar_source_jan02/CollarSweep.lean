import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

open scoped BigOperators Classical
open Finset Function

/-! Coordinate-free scalar multiplier transport over complete touched
supports. It is not a native Sweep implementation. -/
theorem collar_sweep {F S M : Type*} [Fintype F] [DecidableEq S] [CommMonoid M]
    (e : F ≃ F) (j : S → S) (hj : Injective j)
    (touch : F → Finset S) (ht : ∀ f, touch (e f) = (touch f).image j)
    (D : Finset S) (w w' : F → M) (hw : ∀ f, w f = w' (e f)) :
    (∏ f ∈ univ.filter (fun f => touch f ⊆ D), w f) =
      ∏ f ∈ univ.filter (fun f => touch f ⊆ D.image j), w' f := by
  classical
  simp only [Finset.prod_filter]
  rw [← Equiv.prod_comp e (fun f : F =>
    if touch f ⊆ D.image j then w' f else 1)]
  refine Finset.prod_congr rfl fun f _ => ?_
  have hh : touch (e f) ⊆ D.image j ↔ touch f ⊆ D := by
    rw [ht, Finset.image_subset_image_iff hj]
  by_cases hf : touch f ⊆ D
  · rw [if_pos hf,if_pos (hh.mpr hf),hw]
  · rw [if_neg hf,if_neg (mt hh.mp hf)]

#print axioms collar_sweep
