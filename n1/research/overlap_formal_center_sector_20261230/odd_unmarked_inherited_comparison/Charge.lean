import Std

/-!
Number change of the unmarked words. A Boolean records creation
(true) or removal (false). Charge counts number change and does
not compute the exterior ordering sign. We separate these data
also for a spin sign at an antiperiodic seam.
-/
namespace InheritedCharge

abbrev Word := List Bool

def weight (p : Bool) : Int := if p then 1 else -1

def charge : Word → Int
  | [] => 0
  | p :: w => weight p + charge w

def neutral (w : Word) : Prop := charge w % 4 = 0

theorem opposite (p : Bool) : weight (!p) = -weight p := by
  cases p <;> rfl

theorem join (u v : Word) : charge (u ++ v) = charge u + charge v := by
  induction u with
  | nil => simp [charge]
  | cons a u ih => simp only [List.cons_append, charge, ih, Int.add_assoc]

theorem join_neutral {u v : Word} (hu : neutral u) (hv : neutral v) :
    neutral (u ++ v) := by
  unfold neutral at *
  rw [join]
  omega

theorem product_neutral (xs : List Word) (h : ∀ u ∈ xs, neutral u) :
    neutral xs.flatten := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [List.flatten_cons]
    exact join_neutral (h u List.mem_cons_self)
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem reorder {u v : Word} (h : u.Perm v) : charge u = charge v := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [charge, ih]
  | swap a b l => simp only [charge]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem reverse_charge (w : Word) : charge w.reverse = charge w :=
  reorder w.reverse_perm

theorem exchange (w : Word) : charge (w.map Bool.not) = -charge w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, charge, opposite, ih]
    omega

theorem reverse_exchange (w : Word) :
    neutral (w.reverse.map Bool.not) ↔ neutral w := by
  unfold neutral
  rw [exchange, reverse_charge]
  constructor <;> intro h <;> omega

theorem parity (w : Word) : charge w % 2 = (w.length : Int) % 2 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases p <;> simp only [charge, weight, List.length_cons, Bool.false_eq_true,
      ↓reduceIte] <;> omega

theorem neutral_even {w : Word} (h : neutral w) : w.length % 2 = 0 := by
  have := parity w
  unfold neutral at h
  omega

structure Slot where
  key : Nat
  creation : Bool
  negative : Bool

def types (slots : List Slot) : Word := slots.map Slot.creation

/-- The key and winding sign can change independently for each open leg.
Only the number change is compared here. -/
theorem transport (slots : List Slot) (f : Slot → Slot)
    (hf : ∀ s, (f s).creation = s.creation) :
    types (slots.map f) = types slots := by
  induction slots with
  | nil => rfl
  | cons s slots ih =>
    change (f s).creation :: types (slots.map f) = s.creation :: types slots
    rw [hf, ih]

theorem change_signs (slots : List Slot) (seam : Slot → Bool) :
    charge (types (slots.map (fun s => { s with negative := s.negative ^^ seam s }))) =
      charge (types slots) := by
  rw [transport slots (fun s => { s with negative := s.negative ^^ seam s }) (fun _ => rfl)]

/-- Numerator of the quarter-turn filter, in exact real and imaginary
coordinates. Conjugation by the j-th rotation contributes i^(j q). -/
def phase (n : Int) : Int × Int :=
  if n % 4 = 0 then (1, 0)
  else if n % 4 = 1 then (0, 1)
  else if n % 4 = 2 then (-1, 0)
  else (0, -1)

def four (q : Int) : Int × Int :=
  ((phase 0).1 + (phase q).1 + (phase (2*q)).1 + (phase (3*q)).1,
   (phase 0).2 + (phase q).2 + (phase (2*q)).2 + (phase (3*q)).2)

theorem quarter_sum (q : Int) :
    four q = if q % 4 = 0 then (4, 0) else (0, 0) := by
  have cases4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases cases4 with h | h | h | h
  · have a : 2*q % 4 = 0 := by omega
    have b : 3*q % 4 = 0 := by omega
    simp [four, phase, h, a, b]
  · have a : 2*q % 4 = 2 := by omega
    have b : 3*q % 4 = 3 := by omega
    simp [four, phase, h, a, b]
  · have a : 2*q % 4 = 0 := by omega
    have b : 3*q % 4 = 2 := by omega
    simp [four, phase, h, a, b]
  · have a : 2*q % 4 = 2 := by omega
    have b : 3*q % 4 = 1 := by omega
    simp [four, phase, h, a, b]

/-- Apply the filter to the entire ordered product for one comparison.
A single quadratic generator need not be neutral. -/
def retained (pieces : List Word) : Prop :=
  four (charge pieces.flatten) = (4, 0)

theorem retained_iff (pieces : List Word) : retained pieces ↔ neutral pieces.flatten := by
  unfold retained neutral
  rw [quarter_sum]
  split <;> simp_all

/-- A homogeneous contribution reaching the prescribed target rank
passes the filter when the two ranks agree modulo four. -/
theorem preserve_target (pieces : List Word) (source target : Nat)
    (congruent : ((target : Int) - source) % 4 = 0)
    (reaches : (source : Int) + charge pieces.flatten = target) :
    retained pieces := by
  rw [retained_iff, neutral]
  omega

theorem projection_is_global :
    retained [[true, true], [true, true]] ∧ ¬ retained [[true, true]] := by
  rw [retained_iff, retained_iff]
  unfold neutral
  decide

/-- Contract one opposite pair in either order, anywhere among the
remaining slots. Permutations also cover bringing a contact together
and restoring the order of all surviving slots. -/
inductive Reduce : Word → Word → Nat → Prop where
  | finish {x y : Word} (h : x.Perm y) : Reduce x y 0
  | erase {x y z : Word} {n : Nat} (p : Bool)
      (h : x.Perm (p :: (!p) :: y)) (rest : Reduce y z n) : Reduce x z (n+1)

theorem reduction {x y : Word} {n : Nat} (h : Reduce x y n) :
    charge y = charge x ∧ y.length + 2*n = x.length := by
  induction h with
  | finish hp =>
    have := hp.length_eq
    exact ⟨(reorder hp).symm, by omega⟩
  | erase p hp _ ih =>
    have he := reorder hp
    have hl := hp.length_eq
    simp only [charge, opposite] at he
    simp only [List.length_cons] at hl
    constructor <;> omega

theorem opposite_contact (p : Bool) (x y : Word) :
    Reduce (x ++ p :: (!p) :: y) (x ++ y) 1 := by
  apply Reduce.erase (y := y ++ x) p
  · exact List.perm_append_comm
  · exact Reduce.finish List.perm_append_comm

/-- All projected comparisons have to pass their own filter. Reduction
can then join slots belonging to different words and different lists. -/
theorem inherit_charge (incoming : List Word) (changes : List (List Word))
    (h : ∀ w ∈ incoming, neutral w) (hp : ∀ c ∈ changes, retained c)
    {out : Word} {n : Nat}
    (hr : Reduce (incoming.flatten ++ (changes.map List.flatten).flatten) out n) :
    neutral out ∧ out.length % 2 = 0 := by
  have hc : ∀ w ∈ changes.map List.flatten, neutral w := by
    intro w hw
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hw
    exact (retained_iff c).mp (hp c hm)
  have ho := join_neutral (product_neutral incoming h) (product_neutral _ hc)
  have hn : neutral out := by
    unfold neutral at *
    rw [(reduction hr).1]
    exact ho
  exact ⟨hn, neutral_even hn⟩

/-- Use the degree balance of the rectangular substitution for a
nonzero sector. Both plus dimensions are explicit. -/
theorem rectangular (r f g output : Nat) (w : Word) (hn : neutral w)
    (degree : (output : Int) + f = r + charge w + g) :
    ((output : Int) - g) % 4 = ((r : Int) - f) % 4 := by
  unfold neutral at hn
  omega

theorem odd_base (r f g output : Nat) (w : Word)
    (base : ((r : Int) - f) % 4 = 2) (hn : neutral w)
    (degree : (output : Int) + f = r + charge w + g) :
    output ≠ g ∧ ∀ probe : Word, (output : Int) + charge probe = g →
      charge probe % 4 = 2 := by
  have h := rectangular r f g output w hn degree
  constructor
  · intro he
    omega
  · intro probe he
    omega

/-!
At one fixed physical coordinate consecutive canonical operations
act on the empty and occupied states. Strip the scalar signs first.
Here normal forms and the antisymmetrized split concern only this
coordinate. Interchanging distinct coordinates carries its own sign.
-/

inductive Mono where
  | vanish
  | unit
  | single (p : Bool)
  | pair (p : Bool)
  deriving DecidableEq

def prepend (p : Bool) : Mono → Mono
  | .vanish => .vanish
  | .unit => .single p
  | .single b => if p == b then .vanish else .pair p
  | .pair b => if p == b then .vanish else .single p

def normal : Word → Mono
  | [] => .unit
  | p :: w => prepend p (normal w)

def letters : Mono → Word
  | .vanish | .unit => []
  | .single b => [b]
  | .pair b => [b, !b]

def act (p : Bool) : Option Bool → Option Bool
  | none => none
  | some b => if p == b then none else some p

def run (w : Word) (x : Bool) : Option Bool := w.foldr act (some x)

def display (m : Mono) (x : Bool) : Option Bool :=
  match m with
  | .vanish => none
  | .unit => some x
  | .single b => act b (some x)
  | .pair b => act b (act (!b) (some x))

theorem prepend_action (p : Bool) (m : Mono) (x : Bool) :
    display (prepend p m) x = act p (display m x) := by
  cases m with
  | vanish | unit => rfl
  | single b | pair b => cases b <;> cases p <;> cases x <;> rfl

theorem local_normal (w : Word) (x : Bool) : display (normal w) x = run w x := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [normal, prepend_action, ih]
    rfl

theorem surviving_charge (p : Bool) (m : Mono) (h : prepend p m ≠ .vanish) :
    m ≠ .vanish ∧ charge (letters (prepend p m)) = weight p + charge (letters m) := by
  cases m with
  | vanish => exact False.elim (h rfl)
  | unit => exact ⟨by decide, rfl⟩
  | single b | pair b =>
    cases p <;> cases b <;> first | exact False.elim (h rfl) | decide

theorem normal_charge (w : Word) (h : normal w ≠ .vanish) :
    charge (letters (normal w)) = charge w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨hv, he⟩ := surviving_charge p (normal w) h
    rw [normal, he, ih hv, charge]

def amp (w : Word) (x y : Bool) : Int := if run w x = some y then 1 else 0

/-- Twice the ordered coefficient equals twice the antisymmetric
coefficient plus one identity contact. -/
theorem half_contact (b x y : Bool) :
    2 * amp [b, !b] x y =
      (amp [b, !b] x y - amp [!b, b] x y) + amp [] x y := by
  cases b <;> cases x <;> cases y <;> decide

/-- Retain the words of the antisymmetric symbols and the scalar
contact. Weights are handled separately from this support list. -/
def symbols : Mono → List Word
  | .vanish => []
  | .unit => [[]]
  | .single b => [[b]]
  | .pair b => [[b, !b], []]

theorem symbol_bound (m : Mono) :
    (symbols m).length ≤ 2 ∧
      ∀ w ∈ symbols m, w.length ≤ 2 ∧ charge w = charge (letters m) := by
  cases m with
  | vanish | unit => decide
  | single b | pair b => cases b <;> decide

theorem elementary_bound (w : Word) :
    (symbols (normal w)).length ≤ 2 ^ w.length ∧
      ∀ u ∈ symbols (normal w), u.length ≤ 2 ∧ charge u = charge w := by
  obtain ⟨hb, hs⟩ := symbol_bound (normal w)
  constructor
  · cases w with
    | nil => decide
    | cons p w =>
      rw [List.length_cons, Nat.pow_succ]
      have h : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
      omega
  · intro u hu
    have h : normal w ≠ .vanish := by
      intro hv
      simp [hv, symbols] at hu
    exact ⟨(hs u hu).1, (hs u hu).2.trans (normal_charge w h)⟩

/-- One block per physical coordinate in the complete comparison
product. Keep duplicate words when counting the choices. -/
def expand : List Word → List Word
  | [] => [[]]
  | w :: ws => (symbols (normal w)).flatMap fun u =>
      (expand ws).map (fun v => u ++ v)

theorem choices_length (xs ys : List Word) :
    (xs.flatMap (fun u => ys.map (fun v => u ++ v))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem expand_bound (blocks : List Word) :
    (expand blocks).length ≤ 2 ^ blocks.flatten.length ∧
      ∀ u ∈ expand blocks, charge u = charge blocks.flatten := by
  induction blocks with
  | nil => simp [expand]
  | cons w ws ih =>
    obtain ⟨hn, hc⟩ := elementary_bound w
    rw [expand, List.flatten_cons]
    constructor
    · rw [choices_length, List.length_append, Nat.pow_add]
      exact Nat.mul_le_mul hn ih.1
    · intro u hu
      obtain ⟨v, hv, hvu⟩ := List.mem_flatMap.mp hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hvu
      rw [join, join, (hc v hv).2, ih.2 t ht]

/-- From the separately projected regional words to a surviving
Wick output. blocks records the coordinate grouping of their product.
The hypotheses track types only. A valid physical matching supplies
the permutations and reductions, including the cross-list pairs. -/
theorem projected_transfer (incoming : List Word) (changes : List (List Word))
    (hi : ∀ w ∈ incoming, neutral w) (hp : ∀ c ∈ changes, retained c)
    (blocks : List Word) (hg : (changes.map List.flatten).flatten.Perm blocks.flatten)
    (reduced : Word) (hc : reduced ∈ expand blocks)
    {out : Word} {n : Nat} (hr : Reduce (incoming.flatten ++ reduced) out n)
    (r f g output : Nat) (base : ((r : Int) - f) % 4 = 2)
    (degree : (output : Int) + f = r + charge out + g) :
    neutral out ∧ out.length % 2 = 0 ∧ output ≠ g ∧
      ∀ probe : Word, (output : Int) + charge probe = g → charge probe % 4 = 2 := by
  have raw := (inherit_charge incoming changes hi hp
    (Reduce.finish (List.Perm.refl _))).1
  have ho : neutral out := by
    unfold neutral at raw ⊢
    rw [join, reorder hg] at raw
    rw [(reduction hr).1, join, (expand_bound blocks).2 reduced hc]
    exact raw
  exact ⟨ho, neutral_even ho, odd_base r f g output out base ho degree⟩

end InheritedCharge
