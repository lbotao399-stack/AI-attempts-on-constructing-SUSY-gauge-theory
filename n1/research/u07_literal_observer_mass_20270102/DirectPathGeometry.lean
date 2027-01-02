import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Fin
import n1.research.u07_literal_observer_mass_20270102.PathMass

/-! Literal four-dimensional coordinate-order path endpoint geometry.
For an edge on axis a, the three transverse coordinates already
traversed (or not yet traversed) are fixed; five endpoint coordinates
remain. The local lifted box embeds into the physical periodic
coordinate space when its side does not exceed the torus side.
-/

namespace U07DirectPathGeometry
noncomputable section
open Function

abbrev Coord := Fin 4 → ℤ
abbrev Box (m : ℕ) := Fin 4 → Fin m

/-- At the axis-a part of the ordered z-to-x path, earlier axes
have reached x and later axes still have z. The same positive
edge base is used for either direction of traversal. -/
def axisPoint (x z : Coord) (a : Fin 4) (k : ℤ) : Coord :=
  fun i => if i < a then x i else if i = a then k else z i

def crosses (x z w : Coord) (a : Fin 4) : Prop :=
  min (x a) (z a) ≤ w a ∧ w a < max (x a) (z a) ∧
    axisPoint x z a (w a) = w

theorem earlier_coord (x z w : Coord) (a i : Fin 4)
    (h : crosses x z w a) (hi : i < a) : x i = w i := by
  have he := congrFun h.2.2 i
  simpa [axisPoint, hi] using he

theorem later_coord (x z w : Coord) (a i : Fin 4)
    (h : crosses x z w a) (hi : a < i) : z i = w i := by
  have he := congrFun h.2.2 i
  simpa [axisPoint, not_lt_of_ge (le_of_lt hi), ne_of_gt hi] using he

/-- The next positive edge starts at the lower axis coordinate;
the backward traversal reads the same positive edge backwards. -/
theorem positive_step (x z : Coord) (a : Fin 4) (k : ℤ) :
    axisPoint x z a (k+1) =
      (fun i => if i = a then axisPoint x z a k i + 1
        else axisPoint x z a k i) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [axisPoint]
  · by_cases hl : i < a <;> simp [axisPoint, hi, hl]

variable {m : ℕ}

/-- Direct coordinate-order segment, in the common finite lift. -/
def boxAxisPoint (x z : Box m) (a : Fin 4) (k : Fin m) : Box m :=
  fun i => if i < a then x i else if i = a then k else z i

noncomputable def boxAxisEdges (x z : Box m) (a : Fin 4) : Finset (Box m) := by
  classical
  exact (Finset.Ico (min (x a) (z a)) (max (x a) (z a))).image (boxAxisPoint x z a)


/-- Transverse condition in the actual finite coordinate box.
Longitudinal interval condition only restricts this larger set. -/
def Transverse (a : Fin 4) (w : Box m) (p : Box m × Box m) : Prop :=
  (∀ i : Fin 4, i < a → p.1 i = w i) ∧
  (∀ i : Fin 4, a < i → p.2 i = w i)

theorem box_crosses_transverse (x z w : Box m) (a : Fin 4)
    (h : w ∈ boxAxisEdges x z a) : Transverse a w (x,z) := by
  classical
  unfold boxAxisEdges at h
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
  constructor
  · intro i hi
    have hh := congrFun he i
    simpa [boxAxisPoint, hi] using hh
  · intro i hi
    have hh := congrFun he i
    simpa [boxAxisPoint, not_lt_of_ge (le_of_lt hi), ne_of_gt hi] using hh

local instance (a : Fin 4) (w : Box m) : DecidablePred (Transverse a w) :=
  Classical.decPred _

noncomputable def freeKey (a : Fin 4) (w : Box m) :
    {p : Box m × Box m // Transverse a w p} →
    Fin m × Fin m × (Fin 3 → Fin m) :=
  fun p => (p.1.1 a, p.1.2 a,
    fun k => if a.succAbove k < a then p.1.2 (a.succAbove k)
      else p.1.1 (a.succAbove k))

theorem freeKey_injective (a : Fin 4) (w : Box m) :
    Injective (freeKey a w) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> funext i
  · by_cases hi : i = a
    · subst i
      exact congrArg Prod.fst h
    · by_cases hl : i < a
      · exact (p.2.1 i hl).trans (q.2.1 i hl).symm
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
        have hh := congrArg (fun v : Fin m × Fin m × (Fin 3 → Fin m) =>
          v.2.2 k) h
        simpa [freeKey, hk, hl] using hh
  · by_cases hi : i = a
    · subst i
      exact congrArg (fun v => v.2.1) h
    · by_cases hl : i < a
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hi
        have hh := congrArg (fun v : Fin m × Fin m × (Fin 3 → Fin m) =>
          v.2.2 k) h
        simpa [freeKey, hk, hl] using hh
      · have hr : a < i := lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hi)
        exact (p.2.2 i hr).trans (q.2.2 i hr).symm

theorem transverse_card (a : Fin 4) (w : Box m) :
    Fintype.card {p : Box m × Box m // Transverse a w p} ≤ m^5 := by
  classical
  calc
    _ ≤ Fintype.card (Fin m × Fin m × (Fin 3 → Fin m)) :=
      Fintype.card_le_of_injective (freeKey a w) (freeKey_injective a w)
    _ = m^5 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
      ring

/-- A shifted interval of m coordinate digits gives a unique periodic
lift as long as m ≤ the physical torus side n. -/
def shiftedCoord (n : ℕ) (c : ZMod n) (k : Fin m) : ZMod n :=
  (k.val : ZMod n) + c

theorem shiftedCoord_injective (n : ℕ) (c : ZMod n) (hm : m ≤ n) :
    Injective (shiftedCoord n c : Fin m → ZMod n) := by
  intro x y h
  apply Fin.ext
  change (x.val : ZMod n) + c = (y.val : ZMod n) + c at h
  have hu : (x.val : ZMod n) = (y.val : ZMod n) :=
    add_right_cancel h
  have hv := congrArg ZMod.val hu
  simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le x.isLt hm),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le y.isLt hm)] using hv

def periodicBox (n : ℕ) (c : Fin 4 → ZMod n) (x : Box m) :
    Fin 4 → ZMod n := fun i => shiftedCoord n (c i) (x i)

theorem periodicBox_injective (n : ℕ) (c : Fin 4 → ZMod n) (hm : m ≤ n) :
    Injective (periodicBox (m:=m) n c) := by
  intro x y h
  funext i
  exact shiftedCoord_injective n (c i) hm (congrFun h i)

/-- On the unique lifted box, the physical periodic pair map does
not duplicate crossing pairs. The count is of endpoint pairs,
not path-choice labels; summing endpoint probabilities separately
is essential in the original observer. -/
theorem periodicPair_injective (n : ℕ) (c : Fin 4 → ZMod n) (hm : m ≤ n)
    (a : Fin 4) (w : Box m) :
    Injective (fun p : {p : Box m × Box m // Transverse a w p} =>
      (periodicBox n c p.1.1, periodicBox n c p.1.2)) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · exact periodicBox_injective n c hm (congrArg Prod.fst h)
  · exact periodicBox_injective n c hm (congrArg Prod.snd h)

/-- No extra root multiplicity: x is in one disjoint child box
of the original centered digit partition. -/
theorem literal_child_root_unique (n L : ℕ) [NeZero (n*L)]
    (c : U07LiteralObserver.Fine n L)
    (x : U07LiteralObserver.NativeSite (n*L))
    (r : U07LiteralObserver.NativeSite n)
    (d : U07LiteralObserver.NativeSite L)
    (h : U07LiteralObserver.nativeChild n L c (r,d) = x) :
    r = ((U07LiteralObserver.nativeChild n L c).symm x).1 := by
  have he := congrArg (U07LiteralObserver.nativeChild n L c).symm h
  simpa using congrArg Prod.fst he

#print axioms U07DirectPathGeometry.positive_step
#print axioms U07DirectPathGeometry.box_crosses_transverse
#print axioms U07DirectPathGeometry.literal_child_root_unique
#print axioms U07DirectPathGeometry.earlier_coord
#print axioms U07DirectPathGeometry.later_coord
#print axioms U07DirectPathGeometry.freeKey_injective
#print axioms U07DirectPathGeometry.transverse_card
#print axioms U07DirectPathGeometry.shiftedCoord_injective
#print axioms U07DirectPathGeometry.periodicBox_injective
#print axioms U07DirectPathGeometry.periodicPair_injective
end
end U07DirectPathGeometry
