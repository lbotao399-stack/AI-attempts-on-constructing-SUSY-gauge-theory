import SectorClient

/- Scalar two-face sum in BPress.Neumann. The derivation of the
   geometric inputs from the actual template is in the README. -/
set_option autoImplicit false
namespace Port1655

theorem two_seats {S : Type} (evalAt : S → Label)
    (unique : ∀ x y, evalAt x = evalAt y → x = y)
    (seat : Label → S) (distinct : seat 0 ≠ seat 1) :
    ∀ x, x = seat 0 ∨ x = seat 1 := by
  have ne : evalAt (seat 0) ≠ evalAt (seat 1) := fun e => distinct (unique _ _ e)
  have h : ∀ a b c : Label, a ≠ b → c = a ∨ c = b := by decide
  intro x
  exact (h _ _ (evalAt x) ne).imp (unique _ _) (unique _ _)

def orbitSum {R : Type} [Add R] (m : Label → Label → R) :=
  (m 0 0 + m 0 1) + (m 1 0 + m 1 1)

/- The price and every source coefficient may be different on the
   two relative orbits. Only simultaneous flips are assumed here. -/
theorem two_orbits {R : Type} [Add R] (comm : ∀ x y : R, x+y = y+x)
    (m : Label → Label → R) (diagonal : m 1 1 = m 0 0) (mixed : m 1 0 = m 0 1) :
    orbitSum m = (m 0 0 + m 0 1) + (m 0 0 + m 0 1) := by
  rw [orbitSum,diagonal,mixed,comm (m 0 1) (m 0 0)]

theorem separated {D P R : Type} [LE D] [Add D] [Zero R]
    (dist : P → P → D) (rad : D) (a b x : P) (u v : R)
    (triangle : ∀ p q t, dist t p ≤ rad → dist t q ≤ rad → dist p q ≤ rad + rad)
    (gap : ¬ dist a b ≤ rad + rad)
    (left : u ≠ 0 → dist x a ≤ rad) (right : v ≠ 0 → dist x b ≤ rad) :
    u = 0 ∨ v = 0 := by
  by_cases h : u = 0
  · exact Or.inl h
  · right
    exact Classical.byContradiction (fun g => gap (triangle a b x (left h) (right g)))

theorem scalar_sum {R : Type} [Zero R] [Add R] (comm : ∀ x y : R, x+y = y+x)
    (zero : ∀ x : R, x+0 = x) (m : Label → Label → R) (q : R)
    (diagonal : m 1 1 = m 0 0) (mixed : m 1 0 = m 0 1)
    (constant : ∀ i j, m i j ≠ 0 → m i j = q)
    (disjoint : m 0 0 = 0 ∨ m 0 1 = 0) :
    orbitSum m = 0 ∨ orbitSum m = q + q := by
  have single (i j : Label) : m i j + m i j = 0 ∨ m i j + m i j = q + q := by
    by_cases h : m i j = 0
    · left; rw [h,zero]
    · right; rw [constant i j h]
  rw [two_orbits comm m diagonal mixed]
  rcases disjoint with h | h
  · rw [h,comm 0 (m 0 1),zero]
    exact single 0 1
  · rw [h,zero]
    exact single 0 0

#print axioms two_seats
#print axioms two_orbits
#print axioms separated
#print axioms scalar_sum
end Port1655
