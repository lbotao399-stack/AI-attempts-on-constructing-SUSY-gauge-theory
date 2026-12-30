import Std

/-! Inheritance of the periodic diameter test, including extremal offsets.
r denotes one thirty-second of the side. Arbitrary integer lifts are allowed. -/
namespace InheritedGeometry

abbrev Site := Fin 4 → Int
abbrev Region := Site → Prop
def parent (L : Int) (x : Site) : Site := fun i => (x i + (L - 1) / 2) / L

def Near (r x y : Int) : Prop :=
  ∃ a : Int, -r < x - y - 32*r*a ∧ x - y - 32*r*a < r

def Small (r : Int) (X : Region) : Prop :=
  ∀ x, X x → ∀ y, X y → ∀ i, Near r (x i) (y i)

def Keeps (L : Int) (X Y : Region) : Prop :=
  ∀ x, X x → Y (parent L x)

theorem spread (L : Int) (hl : 0 < L) (x y : Site) (i : Fin 4) :
    -L < (x i - y i) - L*(parent L x i - parent L y i) ∧
    (x i - y i) - L*(parent L x i - parent L y i) < L := by
  let a := x i + (L - 1) / 2
  let b := y i + (L - 1) / 2
  have h₁ := Int.ediv_add_emod a L
  have h₂ := Int.ediv_add_emod b L
  have h₃ := Int.emod_nonneg a (show L ≠ 0 by omega)
  have h₄ := Int.emod_nonneg b (show L ≠ 0 by omega)
  have h₅ := Int.emod_lt_of_pos a hl
  have h₆ := Int.emod_lt_of_pos b hl
  change -L < (x i - y i) - L*(a/L - b/L) ∧ (x i - y i) - L*(a/L - b/L) < L
  rw [Int.mul_sub]
  have h : a - b = x i - y i := by dsimp [a,b]; omega
  omega

theorem transportDeck (L r a : Int) : 32 * (L*r) * a = L*(32*r*a) := by
  rw [Int.mul_left_comm 32 L r, Int.mul_assoc L]

theorem strictLift (L r a u v : Int) (hl : 0 < L)
    (low : -r < v - 32*r*a) (high : v - 32*r*a < r)
    (lo : -L < u - L*v) (hi : u - L*v < L) :
    -(L*r) < u - 32*(L*r)*a ∧ u - 32*(L*r)*a < L*r := by
  have l := Int.mul_le_mul_of_nonneg_left
    (show 1-r ≤ v - 32*r*a by omega) (show 0 ≤ L by omega)
  have h := Int.mul_le_mul_of_nonneg_left
    (show v - 32*r*a ≤ r-1 by omega) (show 0 ≤ L by omega)
  simp only [Int.mul_sub, Int.mul_one] at l h
  rw [transportDeck]
  omega

theorem childNear {L r : Int} (hl : 0 < L) {x y : Site} {i : Fin 4}
    (h : Near r (parent L x i) (parent L y i)) :
    Near (L*r) (x i) (y i) := by
  obtain ⟨a,lo,hi⟩ := h
  have d := spread L hl x y i
  exact ⟨a,strictLift L r a _ _ hl lo hi d.1 d.2⟩

theorem childSmall {L r : Int} {X Y : Region} (hl : 0 < L)
    (keep : Keeps L X Y) (s : Small r Y) : Small (L*r) X := by
  intro x hx y hy i
  exact childNear hl (s _ (keep x hx) _ (keep y hy) i)

theorem subsetSmall {r : Int} {X Y : Region}
    (sub : ∀ x, X x → Y x) (s : Small r Y) : Small r X :=
  fun x hx y hy => s x (sub x hx) y (sub y hy)

theorem distantParent {L r : Int} {X Y : Region} (hl : 0 < L)
    (keep : Keeps L X Y) (bad : ¬Small (L*r) X) : ¬Small r Y :=
  fun h => bad (childSmall hl keep h)

/-- One path from a difference through merges, symmetries and scale changes. -/
inductive Inherited : Int → Region → Prop where
  | born {r X} (large : ¬Small r X) : Inherited r X
  | merge {r X Y} (old : Inherited r X) (incl : ∀ x, X x → Y x) : Inherited r Y
  | symmetry {r X Y} (old : Inherited r X)
      (iso : Small r Y ↔ Small r X) : Inherited r Y
  | block {r L X Y} (hl : 0 < L) (old : Inherited (L*r) X)
      (retained : Keeps L X Y) : Inherited r Y

theorem neverShort {r : Int} {Y : Region} (history : Inherited r Y) :
    ¬Small r Y := by
  induction history with
  | born h => exact h
  | merge _ sub ih => exact fun s => ih (subsetSmall sub s)
  | symmetry _ iso ih => exact fun s => ih (iso.mp s)
  | block hl _ keep ih => exact distantParent hl keep ih

theorem boundary (r : Int) (h : 0 < r) : ¬Near r r 0 := by
  rintro ⟨a,l,u⟩
  by_cases ha : 0 < a
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega)
      (show 0 ≤ 32*r by omega)
    rw [Int.mul_one] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show a ≤ 0 by omega)
      (show 0 ≤ 32*r by omega)
    rw [Int.mul_zero] at this
    omega

theorem pointSmall (x : Site) (r : Int) (hr : 0 < r) :
    Small r (fun y => y = x) := by
  intro p hp q hq i
  change p = x at hp
  change q = x at hq
  subst p
  subst q
  refine ⟨0, ?_⟩
  rw [Int.mul_zero]
  omega

theorem forgetting (r : Int) (hr : 0 < r) :
    ∃ X Y, Inherited r X ∧ Small r Y ∧ (∀ x, Y x → X x) := by
  let a : Site := fun _ => r
  let b : Site := fun _ => 0
  refine ⟨fun x => x = a ∨ x = b, fun x => x = b, ?_, pointSmall b r hr,
    fun _ h => Or.inr h⟩
  exact .born fun s => boundary r hr (s a (Or.inl rfl) b (Or.inr rfl) 0)

theorem allChildren {ι : Type} {L r : Int} {X : ι → Region} {Y : Region}
    (hl : 0 < L) (keep : ∀ i, Keeps L (X i) Y) (s : Small r Y) :
    Small (L*r) (fun x => ∃ i, X i x) := by
  apply childSmall hl _ s
  rintro x ⟨i,h⟩
  exact keep i x h

end InheritedGeometry
