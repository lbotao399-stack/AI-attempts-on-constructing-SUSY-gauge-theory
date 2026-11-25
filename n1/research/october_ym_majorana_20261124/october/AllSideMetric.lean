-- SPDX-License-Identifier: Apache-2.0
import YM.Next.FREE_KERNELS.Ground

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Lattice Laurent Bloch Precision Next.Free

/-- The inverse interval is the reciprocal of the *same* interval, for the
    whole family and every finite side, including the one-site torus. -/
theorem reciprocal_all_sides {ι : Type*} {m : Type} [Fintype m] [DecidableEq m]
    {A : ι → Row m m} (h : Warm A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ (i : ι) (n : Side),
      Numeric ((A i).acts n) v C ∧ Numeric ((oppositeRow (A i)).acts n) C⁻¹ v⁻¹ := by
  obtain ⟨v, C, hv, hC, hf⟩ := h.funds
  obtain ⟨hi, hc⟩ := heated h
  refine ⟨v, C, hv, hC, fun i n => ⟨(obey_band _ (h.stock.whole i) (hf i) n).2, ?_⟩⟩
  apply (obey_band _ (hi.stock.whole i) ?_ n).2
  intro p hp
  have he := (hc i).1.echo (inside p) (inside_base hp)
  unfold inside at he
  simp only [Row.periods] at he
  rw [he]
  exact (band_bill (hf i p hp).1 (hf i p hp).2 hv hC).2

/-- A common two-form band for all histories is constructed before specifying
    a clip, torus side, or gauge group. -/
theorem history_all_sides (j : ℕ) (k l : ℝ) (hj : 4 ≤ j) (hk : 0 < k) (hl : 0 ≤ l) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ (R : Train j) (n : Side),
      Numeric ((pledge k l R).acts n) v C ∧ Numeric ((amend k l R).acts n) C⁻¹ v⁻¹ :=
  reciprocal_all_sides (pledge_warm k l hk hl hj (fun R : Train j => R))

end YM.OctoberReview

#print axioms YM.OctoberReview.reciprocal_all_sides
#print axioms YM.OctoberReview.history_all_sides
