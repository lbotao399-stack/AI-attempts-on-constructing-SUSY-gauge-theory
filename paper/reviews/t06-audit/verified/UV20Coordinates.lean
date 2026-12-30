import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
Standalone UV20 coordinate donor (new, not replayed at creation).
A native fine lattice of side 3n is represented by cell and ternary digit
coordinates; one last-link coordinate per cell/direction is replaced by
its ordered triple product. This is an exact isomorphism for any group.
Haar disintegration then follows by finite product Fubini and the
left-invariance on each solved last-link variable, not from this Equiv alone.
-/
namespace UV20Coordinates
variable {G : Type*} [Group G]
abbrev Site (n : ℕ) := Fin 4 → Fin n
abbrev Digit := Fin 4 → Fin 3
abbrev Link (n : ℕ) := (Site n × Digit) × Fin 4
abbrev Fine (n : ℕ) := Link n → G

def digit (i : Fin 4) (k : Fin 3) : Digit := fun j => if j=i then k else 0

lemma digit_eq_iff (i : Fin 4) (k l : Fin 3) :
    digit i k = digit i l ↔ k=l := by
  constructor
  · intro h
    have h' := congrFun h i
    simpa [digit] using h'
  · intro h; subst l; rfl

lemma digit_zero_ne_last (i : Fin 4) : digit i 0 ≠ digit i 2 := by
  intro h
  have h' := (digit_eq_iff i 0 2).mp h
  omega

lemma digit_one_ne_last (i : Fin 4) : digit i 1 ≠ digit i 2 := by
  intro h
  have h' := (digit_eq_iff i 1 2).mp h
  omega

def triple {n : ℕ} (U : Fine (G:=G) n) (x : Site n) (i : Fin 4) : G :=
  U ((x,digit i 0),i) * U ((x,digit i 1),i) * U ((x,digit i 2),i)

def forward {n : ℕ} (U : Fine (G:=G) n) : Fine (G:=G) n := fun e =>
  if e.1.2 = digit e.2 2 then triple U e.1.1 e.2 else U e

def backward {n : ℕ} (V : Fine (G:=G) n) : Fine (G:=G) n := fun e =>
  if e.1.2 = digit e.2 2 then
    (V ((e.1.1,digit e.2 0),e.2) * V ((e.1.1,digit e.2 1),e.2))⁻¹ * V e
  else V e

theorem backward_forward {n : ℕ} (U : Fine (G:=G) n) :
    backward (forward U) = U := by
  funext e
  rcases e with ⟨⟨x,d⟩,i⟩
  by_cases h : d = digit i 2
  · subst d
    simp [backward, forward, triple, digit_zero_ne_last, digit_one_ne_last]
    group
  · simp [backward, forward,h]

theorem forward_backward {n : ℕ} (V : Fine (G:=G) n) :
    forward (backward V) = V := by
  funext e
  rcases e with ⟨⟨x,d⟩,i⟩
  by_cases h : d = digit i 2
  · subst d
    simp [backward, forward, triple, digit_zero_ne_last, digit_one_ne_last, mul_assoc]
  · simp [backward, forward,h]

def coordinateEquiv (n : ℕ) : Fine (G:=G) n ≃ Fine (G:=G) n where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward

theorem solved_coordinate {n : ℕ} (U : Fine (G:=G) n) (x : Site n) (i : Fin 4) :
    coordinateEquiv n U ((x,digit i 2),i) = triple U x i := by
  simp [coordinateEquiv, forward]

theorem unsolved_coordinate {n : ℕ} (U : Fine (G:=G) n)
    (x : Site n) (d : Digit) (i : Fin 4) (h : d ≠ digit i 2) :
    coordinateEquiv n U ((x,d),i) = U ((x,d),i) := by
  simp [coordinateEquiv, forward,h]

/-- Per-axis actual coordinate pairing, no periodic-wrap ambiguity for the
fundamental cell. -/
def joinCoord {n : ℕ} (a : Fin n) (d : Fin 3) : Fin (3*n) :=
  ⟨3*a.val+d.val, by omega⟩

def splitCoord {n : ℕ} (y : Fin (3*n)) : Fin n × Fin 3 :=
  (⟨y.val/3, by omega⟩, ⟨y.val%3, by omega⟩)

theorem split_join {n : ℕ} (a : Fin n) (d : Fin 3) : splitCoord (joinCoord a d)=(a,d) := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [splitCoord,joinCoord] <;> omega

theorem join_split {n : ℕ} (y : Fin (3*n)) : joinCoord (splitCoord y).1 (splitCoord y).2=y := by
  apply Fin.ext
  simp only [splitCoord,joinCoord]
  omega

def axisEquiv (n : ℕ) : (Fin n × Fin 3) ≃ Fin (3*n) where
  toFun p := joinCoord p.1 p.2
  invFun := splitCoord
  left_inv p := split_join p.1 p.2
  right_inv := join_split

def siteEquiv (n : ℕ) : (Site n × Digit) ≃ Site (3*n) where
  toFun p := fun i => joinCoord (p.1 i) (p.2 i)
  invFun y := (fun i => (splitCoord (y i)).1, fun i => (splitCoord (y i)).2)
  left_inv p := by
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (split_join (p.1 i) (p.2 i))
    · exact congrArg Prod.snd (split_join (p.1 i) (p.2 i))
  right_inv y := by funext i; exact join_split (y i)

#print axioms backward_forward
#print axioms forward_backward
#print axioms siteEquiv
end UV20Coordinates
