import Std

/-!
Finite matching step for Issue 1655, input 2132234d97c878a75827fbc268fe8642d228f42d.
See overlap_occupied_regions_dec24.md §2 and overlap_division_sites_dec24.md §2
in n1/research/overlap_adjoint_20261205. The matching is unoriented. The
total order on the surviving occurrences is only for assigning the sender.
The Wick sign and the deck factors belong to the coefficients.
-/

namespace MarkedMultiscale.Slots

/-- Raw centered, projected incoming, and reduced comparison letters. -/
inductive Pool where
  | raw | incoming | comparison
  deriving DecidableEq

/-- The signed coordinate includes the creation or removal flag.
The list and all spin and color indices survive period reduction. -/
structure Slot (X : Type) where
  pool : Pool
  creation : Bool
  site : Fin 4 → X
  spin : Fin 4
  color : Fin 3

abbrev Lift := Slot Int
abbrev Physical (N : Nat) := Slot (Fin N)

def residue (N : Nat) [NeZero N] (a : Int) : Fin N :=
  ⟨(a % (N : Int)).toNat, by
    have hn := Nat.zero_lt_of_ne_zero (NeZero.ne N)
    have he := Int.emod_lt_of_pos a (show 0 < (N : Int) by omega)
    omega⟩

def physical (N : Nat) [NeZero N] (s : Lift) : Physical N :=
  ⟨s.pool, s.creation, fun i => residue N (s.site i), s.spin, s.color⟩

def shift (N : Nat) (s : Lift) (k : Fin 4 → Int) : Lift :=
  { s with site := fun i => s.site i + (N : Int) * k i }

theorem physical_shift (N : Nat) [NeZero N] (s : Lift) (k : Fin 4 → Int) :
    physical N (shift N s k) = physical N s := by
  simp [physical, shift, residue, Int.add_mul_emod_self_left]

/-- In the three real color axes, the signs of Ad(I^u J^v) have bits
v, u, u xor v. Each of the four AP seams flips the corresponding bit. -/
def seam (c : Fin 3) (u v : Bool) : Bool :=
  !(if c = 0 then v else if c = 1 then u else xor u v)

def turns (u v : Fin 4 → Bool) (c : Fin 3) (k : Fin 4 → Int) : Int :=
  let a := fun i => if seam c (u i) (v i) then k i else 0
  a 0 + a 1 + a 2 + a 3

def deckSign (u v : Fin 4 → Bool) (c : Fin 3) (k : Fin 4 → Int) : Int :=
  if turns u v c k % 2 = 0 then 1 else -1

theorem deckSign_sq (u v : Fin 4 → Bool) (c : Fin 3) (k : Fin 4 → Int) :
    deckSign u v c k * deckSign u v c k = 1 := by
  unfold deckSign
  split <;> decide

theorem deckSign_add (u v : Fin 4 → Bool) (c : Fin 3) (k l : Fin 4 → Int) :
    deckSign u v c (fun i => k i + l i) = deckSign u v c k * deckSign u v c l := by
  have h : turns u v c (fun i => k i + l i) = turns u v c k + turns u v c l := by
    have term (i : Fin 4) :
        (if seam c (u i) (v i) then k i + l i else 0) =
        (if seam c (u i) (v i) then k i else 0) +
        (if seam c (u i) (v i) then l i else 0) := by
      split <;> simp_all
    simp only [turns, term]
    omega
  unfold deckSign
  rw [h]
  split <;> split <;> split <;> omega

/-- Fixed points mean open slots. A two-cycle is a Wick pair. -/
structure Matching (m : Nat) where
  mate : Fin m → Fin m
  back : ∀ i, mate (mate i) = i

inductive Move (α : Type) where
  | keep
  | send (target : α)
  | accept

variable {m : Nat} {α : Type}

def distinct (key : Fin m → α) : Prop :=
  ∀ i j, key i = key j → i = j

def code (key : Fin m → α) (f : Matching m) (i : Fin m) : Move α :=
  if i < f.mate i then .send (key (f.mate i))
  else if f.mate i = i then .keep else .accept

theorem send_iff (key : Fin m → α) (f : Matching m) (i : Fin m) (a : α) :
    code key f i = .send a ↔ i < f.mate i ∧ key (f.mate i) = a := by
  unfold code
  split <;> simp_all
  split <;> simp <;> omega

theorem keep_iff (key : Fin m → α) (f : Matching m) (i : Fin m) :
    code key f i = .keep ↔ f.mate i = i := by
  unfold code
  split
  · simp
    omega
  · simp

theorem accept_iff (key : Fin m → α) (f : Matching m) (j : Fin m) :
    code key f j = .accept ↔ f.mate j < j := by
  unfold code
  split <;> simp <;> omega

theorem sender_iff {key : Fin m → α} (hd : distinct key) (f : Matching m) (i j : Fin m) :
    code key f i = .send (key j) ↔ code key f j = .accept ∧ i = f.mate j := by
  rw [send_iff, accept_iff]
  constructor
  · rintro ⟨lt, eq⟩
    have h := hd _ _ eq
    subst j
    simp [f.back, lt]
  · rintro ⟨lt, rfl⟩
    simp [f.back, lt]

/-- Every acceptance has exactly one sender, even if some lists are empty. -/
theorem unique_sender {key : Fin m → α} (hd : distinct key) (f : Matching m) (j : Fin m)
    (hj : code key f j = .accept) :
    ∃ i, code key f i = .send (key j) ∧
         ∀ i', code key f i' = .send (key j) → i' = i := by
  exact ⟨f.mate j, (sender_iff hd f _ j).mpr ⟨hj, rfl⟩,
    fun i' hi => ((sender_iff hd f i' j).mp hi).2⟩

theorem code_injective {key : Fin m → α} (hd : distinct key) (f g : Matching m)
    (same : ∀ i, code key f i = code key g i) : f = g := by
  have fw (i : Fin m) (lt : i < f.mate i) : f.mate i = g.mate i := by
    have h := (send_iff key f i _).mpr ⟨lt, rfl⟩
    rw [same i] at h
    exact hd _ _ ((send_iff key g i _).mp h).2.symm
  have eq : f.mate = g.mate := by
    funext i
    by_cases hi : f.mate i = i
    · have h := (keep_iff key f i).mpr hi
      rw [same i] at h
      exact hi.trans ((keep_iff key g i).mp h).symm
    by_cases lt : i < f.mate i
    · exact fw i lt
    have h := fw (f.mate i) (by rw [f.back]; omega)
    rw [f.back] at h
    exact (g.back (f.mate i)).symm.trans (congrArg g.mate h.symm)
  cases f
  cases g
  simp_all

/-- Lifts and winding choices never create additional acceptors.
The hypothesis belongs to a surviving word after signed-coordinate reduction. -/
theorem physical_code_injective (N : Nat) [NeZero N] (s : Fin m → Lift)
    (hd : distinct (fun i => physical N (s i))) (k l : Fin m → Fin 4 → Int)
    (f g : Matching m)
    (same : ∀ i, code (fun j => physical N (shift N (s j) (k j))) f i =
                  code (fun j => physical N (shift N (s j) (l j))) g i) : f = g := by
  apply code_injective hd
  simpa only [physical_shift] using same

/-!
The finite absolute majorant uses natural weights. For rational nonnegative
row costs clear one common denominator per row. There is one move from
each row in every term. An open or send move can already sum all kernels
with those endpoints. Analytic bounds for the resulting row totals remain
separate inputs.
-/
section Majorant

variable {ι β : Type}

def total (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + total w as

private theorem total_append (w : α → Nat) (xs ys : List α) :
    total w (xs ++ ys) = total w xs + total w ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

/-- A distinct family can spend each available code at most once.
The list of available codes itself can overcount. -/
private theorem total_injection (f : α → β) (w : β → Nat)
    (inj : ∀ x y, f x = f y → x = y)
    (xs : List α) (ys : List β) (nd : xs.Nodup)
    (inside : ∀ x ∈ xs, f x ∈ ys) :
    total (fun x => w (f x)) xs ≤ total w ys := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (inside x (by simp))
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp nd
    have sub (y : α) (hy : y ∈ xs) : f y ∈ l ++ r := by
      have hne : f y ≠ f x := by
        intro e
        exact hx ((inj y x e) ▸ hy)
      have h := inside y (by simp [hy])
      simpa only [List.mem_append, List.mem_cons, hne, false_or] using h
    have h := ih (l ++ r) hxs sub
    rw [total_append] at h
    rw [total, total_append, total]
    omega

def score (w : ι → α → Nat) : List (ι × α) → Nat
  | [] => 1
  | (i,a) :: rest => w i a * score w rest

def rowProduct (w : ι → α → Nat) (rows : ι → List α) : List ι → Nat
  | [] => 1
  | i :: rest => total (w i) (rows i) * rowProduct w rows rest

def choices (rows : ι → List α) : List ι → List (List (ι × α))
  | [] => [[]]
  | i :: rest => (rows i).flatMap fun a => (choices rows rest).map (List.cons (i,a))

private theorem score_prepend (w : ι → α → Nat) (i : ι) (a : α)
    (ys : List (List (ι × α))) :
    total (score w) (ys.map (List.cons (i,a))) = w i a * total (score w) ys := by
  induction ys with
  | nil => simp [total]
  | cons y ys ih => simp [total, score, ih, Nat.mul_add]

private theorem score_row (w : ι → α → Nat) (i : ι) (xs : List α)
    (ys : List (List (ι × α))) :
    total (score w) (xs.flatMap fun a => ys.map (List.cons (i,a))) =
      total (w i) xs * total (score w) ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.flatMap_cons, total_append, score_prepend, ih, total, Nat.add_mul]

theorem independent_total (w : ι → α → Nat) (rows : ι → List α) (is : List ι) :
    total (score w) (choices rows is) = rowProduct w rows is := by
  induction is with
  | nil => simp [total, choices, score, rowProduct]
  | cons i is ih => rw [choices, score_row, ih, rowProduct]

private theorem recorded (f : ι → α) (rows : ι → List α) (ok : ∀ i, f i ∈ rows i)
    (is : List ι) : (is.map fun i => (i, f i)) ∈ choices rows is := by
  induction is with
  | nil => simp [choices]
  | cons i is ih =>
    rw [choices, List.map_cons, List.mem_flatMap]
    exact ⟨f i, ok i, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

def record (key : Fin m → α) (f : Matching m) : List (Fin m × Move α) :=
  (List.finRange m).map fun i => (i, code key f i)

theorem record_injective {key : Fin m → α} (hd : distinct key) (f g : Matching m)
    (h : record key f = record key g) : f = g := by
  apply code_injective hd
  intro i
  have hi : i.val < (List.finRange m).length := by simp
  have hm : i ∈ List.finRange m := by
    have e : (List.finRange m)[i.val] = i := by rw [List.getElem_finRange]; rfl
    exact e ▸ List.getElem_mem hi
  unfold record at h
  exact congrArg Prod.snd (List.map_inj_left.mp h i hm)

/-- Independent row choices majorize every finite set of allowed matchings.
One may impose extra rules such as opposite charges or admissible pairs by
restricting the family. No multiplicity depending on the word is charged. -/
theorem matching_majorant {key : Fin m → α} (hd : distinct key)
    (rows : Fin m → List (Move α)) (w : Fin m → Move α → Nat)
    (fs : List (Matching m)) (nd : fs.Nodup)
    (ok : ∀ f ∈ fs, ∀ i, code key f i ∈ rows i) :
    total (fun f => score w (record key f)) fs ≤ rowProduct w rows (List.finRange m) := by
  rw [← independent_total]
  apply total_injection (record key) (score w) (record_injective hd) fs _ nd
  intro f hf
  exact recorded (code key f) rows (ok f hf) (List.finRange m)

end Majorant

section PoolWitness

/-- Two opposite signs, each present on both the raw and incoming lists.
Erase just the list and two different partial matchings become indistinguishable. -/
def exampleKey (i : Fin 4) : Physical 2 :=
  ⟨if i.val % 2 = 0 then .raw else .incoming, decide (i.val < 2), fun _ => 0,
   if i.val < 2 then 0 else 2, 0⟩

def forgetPool (s : Physical 2) : Physical 2 := { s with pool := .raw }

def parallelPairs : Matching 4 :=
  ⟨fun i => i + 2, by decide⟩

def crossedPairs : Matching 4 :=
  ⟨fun i => 3 - i, by decide⟩

theorem pool_required :
    distinct exampleKey ∧ parallelPairs ≠ crossedPairs ∧
    (∀ i, code (fun j => forgetPool (exampleKey j)) parallelPairs i =
          code (fun j => forgetPool (exampleKey j)) crossedPairs i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have hp := congrArg Slot.pool h
    have hc := congrArg Slot.creation h
    simp only [exampleKey, decide_eq_decide] at hp hc
    split at hp <;> split at hp <;> first | contradiction | omega
  · intro h
    have he := congrArg (fun f : Matching 4 => f.mate 0) h
    exact (by decide : parallelPairs.mate 0 ≠ crossedPairs.mate 0) he
  · simp only [Fin.forall_fin_succ]
    repeat' first | constructor | rfl
    exact fun i => Fin.elim0 i

end PoolWitness

end MarkedMultiscale.Slots
