import Lean

namespace WardPfaffianContact

/-- At a fixed slot, add a sum of vectors that duplicate earlier entries.
The Pfaffian specialization uses additivity in that slot and alternation. -/
theorem shear_of_additive_alternating {V : Type} [Add V] [Zero V]
    (eval : List V → Int) (left right : List V)
    (additive : ∀ x y, eval (left ++ (x+y) :: right) =
      eval (left ++ x :: right) + eval (left ++ y :: right))
    (zeroRight : ∀ x : V, x + 0 = x)
    (duplicate : ∀ x ∈ left, eval (left ++ x :: right) = 0)
    (v : V) (added : List V) (h : ∀ x ∈ added, x ∈ left) :
    eval (left ++ (v + added.foldr (· + ·) 0) :: right) =
      eval (left ++ v :: right) := by
  induction added with
  | nil => simp only [List.foldr_nil, zeroRight]
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rw [additive v, additive a, duplicate a (h a List.mem_cons_self), Int.zero_add]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [additive v] at ht
    exact ht

-- Entry identities for the shear, without any rank assumption.
section EntryIdentities
variable {V : Type} [Add V] (b : V → V → Int)
variable (leftAdd : ∀ x y z, b (x+y) z = b x z + b y z)
variable (rightAdd : ∀ x y z, b x (y+z) = b x y + b x z)
include leftAdd rightAdd

omit leftAdd in
theorem kinetic_entry (x e v : V) (cancel : b x e = -b x v) :
    b x (e+v) = 0 := by
  rw [rightAdd, cancel]
  omega

omit rightAdd in
theorem mixed_entry (e v s : V) :
    b (e+v) s = b e s + b v s := leftAdd e v s

theorem paired_eom_entry (e f v w : V)
    (cancelLeft : b v f = -b v w) (cancelRight : b e w = -b v w) :
    b (e+v) (f+w) = b e f - b v w := by
  rw [leftAdd, rightAdd, rightAdd, cancelLeft, cancelRight]
  omega
end EntryIdentities

/-- Ordered recursion with a fuel guard and zero branches pruned. -/
def pf {V : Type} (m : V → V → Int) : Nat → List V → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | fuel+1, i :: js =>
    ((js.zipIdx).map fun (j,k) =>
      if m i j = 0 then 0 else
        ((-1 : Int)^k) * m i j * pf m fuel (js.eraseIdx k)).sum

theorem ordered_expansion {V : Type} (m : V → V → Int) (fuel : Nat) (i : V) (js : List V) :
    pf m (fuel+1) (i :: js) =
      ((js.zipIdx).map fun (j,k) =>
        ((-1 : Int)^k) * m i j * pf m fuel (js.eraseIdx k)).sum := by
  rw [pf]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  obtain ⟨j,k⟩ := a
  by_cases hz : m i j = 0 <;> simp [hz]

def evalMatrix (m : List (List Int)) : Int :=
  pf (fun i j => (m[i]?.getD [])[j]?.getD 0) (m.length/2) (List.range m.length)

-- The following integer matrices are generated from the pinned corank-four
-- sampler. They retain the project basis and its source ordering. Entries of
-- the two one-EOM borders are multiplied by 34, and those of the two-EOM
-- borders by 578. The common physical Pf(2C) normalizer is 16.
def oneBelowOriginal : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -34, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 4, 0, -16, 0, 0, 0, 0],
  [0, 0, 0, 0, -4, 0, 16, 0, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, -16, 0, -4, 0, 0, -34, 0],
  [0, 0, 0, 0, 16, 0, 4, 0, -16, 0, 0, 0],
  [0, 0, 0, 0, 0, -4, 0, 16, 0, 0, 8, 0],
  [0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17],
  [0, 0, 0, 0, 0, 0, 34, 0, -8, 0, 0, 0],
  [-34, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0]]
-- Pf: 0
def oneBelowSheared : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -34, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 4, 0, -16, 0, 0, 0, 0],
  [0, 0, 0, 0, -4, 0, 16, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -16, 0, -4, 0, 0, -34, 0],
  [0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],
  [0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17],
  [0, 0, 0, 0, 0, 0, 34, 0, -8, 0, 0, 0],
  [-34, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0]]
-- Pf: 0
def oneThresholdOriginal : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -34, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -34],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0],
  [0, 0, 0, 0, 0, 4, 0, -16, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -4, 0, 16, 0, 4, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -16, 0, -4, 0, 0, -34, 0, 0, 0],
  [0, 0, 0, 0, 16, 0, 4, 0, -16, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -4, 0, 16, 0, 0, 8, 0, 0, 0],
  [0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0],
  [0, 0, 0, 0, 0, 0, 34, 0, -8, 0, 0, 0, 0, 0],
  [-34, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0, 0, 0],
  [0, 0, 0, -34, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17],
  [0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0]]
-- Pf: 2907867136
def oneThresholdSheared : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -34, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -34],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0],
  [0, 0, 0, 0, 0, 4, 0, -16, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -4, 0, 16, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -16, 0, -4, 0, 0, -34, 0, 0, 0],
  [0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0],
  [0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0],
  [0, 0, 0, 0, 0, 0, 34, 0, -8, 0, 0, 0, 0, 0],
  [-34, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0, 0, 0],
  [0, 0, 0, -34, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17],
  [0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0]]
-- Pf: 2907867136
def twoThresholdOriginal : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 578, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -578, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -578],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 578, 0],
  [0, 0, 0, 0, 0, 68, 0, -272, 0, -68, 0, 0, 0, 0],
  [0, 0, 0, 0, -68, 0, 272, 0, 68, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -272, 0, -68, 0, 272, 0, 0, 0, 0],
  [0, 0, 0, 0, 272, 0, 68, 0, -272, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -68, 0, 272, 0, -60, 0, 0, 0, 0],
  [0, 0, 0, 0, 68, 0, -272, 0, 60, 0, 0, 0, 0, 0],
  [0, 578, 0, 0, 0, 0, 0, 0, 0, 0, 0, 289, 0, 0],
  [-578, 0, 0, 0, 0, 0, 0, 0, 0, 0, -289, 0, 0, 0],
  [0, 0, 0, -578, 0, 0, 0, 0, 0, 0, 0, 0, 0, -289],
  [0, 0, 578, 0, 0, 0, 0, 0, 0, 0, 0, 0, 289, 0]]
-- Pf: 1123021498208518144
def twoThresholdSheared : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 578, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -578, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -578],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 578, 0],
  [0, 0, 0, 0, 0, 68, 0, -272, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -68, 0, 272, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -272, 0, -68, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 272, 0, 68, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -128, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0],
  [0, 578, 0, 0, 0, 0, 0, 0, 0, 0, 0, 289, 0, 0],
  [-578, 0, 0, 0, 0, 0, 0, 0, 0, 0, -289, 0, 0, 0],
  [0, 0, 0, -578, 0, 0, 0, 0, 0, 0, 0, 0, 0, -289],
  [0, 0, 578, 0, 0, 0, 0, 0, 0, 0, 0, 0, 289, 0]]
-- Pf: 1123021498208518144

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem one_below :
    evalMatrix oneBelowOriginal = 0 ∧ evalMatrix oneBelowSheared = 0 := by decide

theorem one_threshold :
    evalMatrix oneThresholdOriginal = evalMatrix oneThresholdSheared ∧
      289 * evalMatrix oneThresholdOriginal = 16 * (34 : Int)^7 := by decide

theorem two_threshold :
    evalMatrix twoThresholdOriginal = evalMatrix twoThresholdSheared ∧
      4913 * evalMatrix twoThresholdOriginal = 16 * 16 * (578 : Int)^7 := by decide

#print axioms shear_of_additive_alternating
#print axioms ordered_expansion
#print axioms paired_eom_entry
#print axioms one_below
#print axioms one_threshold
#print axioms two_threshold

end WardPfaffianContact
