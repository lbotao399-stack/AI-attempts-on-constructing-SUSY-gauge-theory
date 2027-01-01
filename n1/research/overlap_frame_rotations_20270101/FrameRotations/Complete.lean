import FrameRotations.Adjacent
import FrameRotations.Extension

/-! A prescribed equivariant coordinate change at one level can always be continued to the next. The comparison uses a late pair at these two levels only. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T} {l : LabelRotations T}

theorem change_commutes {N : ℕ} (x z : Iso l N) (g : G) (v : freeM.X N) :
    (x.e.symm.trans z.e) (freeM.rot N g v) =
      freeM.rot N g ((x.e.symm.trans z.e) v) := by
  obtain ⟨u,rfl⟩ := x.e.surjective v
  rw [← x.fixed]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,z.fixed]

theorem continue_iso {N : ℕ} (A : ∀ n, Level F l n) (z : Iso l N) :
    ∃ y : Iso l (N+1), Fits z y := by
  obtain ⟨x,y,h⟩ := adjacent (N := N) A
  obtain ⟨p,t,u⟩ := retract N
  let a := x.e.symm.trans z.e
  let b := extendChange a t
  have eq (g : G) (v : T.dim (N+1)) :
      (y.e.trans b) (action l (N+1) g v) = freeM.rot (N+1) g ((y.e.trans b) v) := by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,y.fixed]
    exact extend_commutes a t _ _ (inc_equivariant N g) (u g) (change_commutes x z g) _
  refine ⟨⟨y.e.trans b,eq⟩,fun v w e => ?_⟩
  change extendChange a t (y.e w) = freeM.inc N (z.e v)
  rw [h v w e,extend_step]
  simp only [a,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

def Ready (A : ∀ n, Level F l n) (i N : ℕ) : Prop :=
  ∀ n ≤ N, Bijective ((A n).A i)

theorem ready (A : ∀ n, Level F l n) (N : ℕ) : ∀ᶠ i in atTop, Ready A i N := by
  induction N with
  | zero =>
    filter_upwards [(A 0).invertible] with i h n hn
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact h
  | succ N ih =>
    filter_upwards [ih,(A (N+1)).invertible] with i h d n hn
    rcases Nat.eq_or_lt_of_le hn with rfl|lt
    · exact d
    · exact h n (Nat.le_of_lt_succ lt)

end FrameRotations

#print axioms FrameRotations.change_commutes
#print axioms FrameRotations.continue_iso
#print axioms FrameRotations.ready
