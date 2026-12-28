import XuGap.BladeBound

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A top coefficient determines a ket satisfying a contraction equation

Choose a missing coordinate of each shorter alternating test and
append it. This raises the tested degree by two, including the
case one step below the full volume. The argument requires no
inverse for the matrix in the equation.
-/

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def Restores (W : Ket I) : Prop :=
  ∀ z, ∃ u, ∀ a, W (remove z a) = -W (raw u a)

omit [DecidableEq I] in
theorem missing_slot (h : k < Fintype.card I) (s : Fin k → I) : ∃ i, ∀ j, i ≠ s j := by
  by_contra! t
  have a : Function.Surjective s := fun i => by
    obtain ⟨j,hj⟩ := t i
    exact ⟨j,hj.symm⟩
  have b := Fintype.card_le_of_surjective s a
  rw [Fintype.card_fin] at b
  exact not_le.mpr h b

theorem descend_two (W : Ket I) (r : Restores W) (h : k < Fintype.card I)
    (t : ∀ g : Fin (k+2) → Test I, W (blade g) = 0) (f : Fin k → Test I) :
    W (blade f) = 0 := by
  refine coordinate_blades _ (fun s _ => ?_) f
  obtain ⟨i,hi⟩ := missing_slot h s
  obtain ⟨u,hu⟩ := r (unitRow i)
  have q := hu (raw (unitRow i) (blade (unitRow ∘ s)))
  have d := remove_disjoint (unitRow i) (unitRow ∘ s)
    (fun j => by rw [Function.comp_apply,unit_pairing,if_neg (hi j)])
  rw [remove_raw,unit_pairing,if_pos rfl,one_smul,d,map_zero,sub_zero,
    raw_apply,raw_apply,← blade_append,t,neg_zero] at q
  exact q

variable {n : ℕ} [NeZero n]

theorem volume_vanish (V : Ket (Slot n)) (r : Restores V) (h : V (volumeBra n) = 0) :
    V = 0 := by
  have d : Fintype.card (Slot n) = slotCount n := by
    rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]
  apply blade_ext
  intro k
  induction k using WellFounded.induction
      (measure (fun k : ℕ => slotCount n - k)).wf with
  | h k ih =>
    intro f
    rcases lt_trichotomy k (slotCount n) with t|rfl|t
    · exact descend_two V r (d.symm ▸ t) (ih (k+2) (show slotCount n - (k+2) < slotCount n-k by omega)) f
    · exact top_ext V h f
    · rw [blade_excess (by omega) f,map_zero,map_zero]

#print axioms XuGap.OriginalMeasure.Occupied.missing_slot
#print axioms XuGap.OriginalMeasure.Occupied.descend_two
#print axioms XuGap.OriginalMeasure.Occupied.volume_vanish

end XuGap.OriginalMeasure.Occupied
