import Std

/-!
First-flag attachment for a finite family of mask corrections.
The ordered choices below retain repetitions. They are positive majorants
before division by the exponential factorial. An attachment is an accounting
choice only. Each correction keeps every read of its enlarged support.
-/

namespace HardAttachment

variable {A F B : Type}

/-- The occurrence list can carry multiplicities or extra labels. -/
def total (w : A → Nat) : List A → Nat
  | [] => 0
  | a :: as => w a + total w as

theorem total_zero (xs : List A) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [total]

theorem total_add (w v : A → Nat) (xs : List A) :
    total (fun x => w x + v x) xs = total w xs + total v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, ih]
    omega

theorem total_scale (w : A → Nat) (k : Nat) (xs : List A) :
    total (fun a => w a * k) xs = total w xs * k := by
  induction xs <;> simp_all [total, Nat.add_mul]

theorem total_mono (w v : A → Nat) (xs : List A) (h : ∀ a, w a ≤ v a) :
    total w xs ≤ total v xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih => exact Nat.add_le_add (h a) ih

theorem total_append (w : A → Nat) (xs ys : List A) :
    total w (xs ++ ys) = total w xs + total w ys := by
  induction xs <;> simp_all [total, Nat.add_assoc]

theorem total_map (w : B → Nat) (f : A → B) (xs : List A) :
    total w (xs.map f) = total (fun a => w (f a)) xs := by
  induction xs <;> simp_all [total]

theorem total_flatMap (w : B → Nat) (f : A → List B) (xs : List A) :
    total w (xs.flatMap f) = total (fun a => total w (f a)) xs := by
  induction xs <;> simp_all [total, total_append]

/-- The order of the flags is fixed once for the whole selection. -/
def owner (flags : List F) (incident : A → F → Bool) (a : A) : Option F :=
  flags.find? (incident a)

def covered (flags : List F) (incident : A → F → Bool) (xs : List A) : Prop :=
  ∀ a ∈ xs, ∃ f ∈ flags, incident a f = true

theorem first_incident (flags : List F) (incident : A → F → Bool) (a : A)
    (ha : ∃ f ∈ flags, incident a f = true) :
    ∃ f ∈ flags, owner flags incident a = some f ∧ incident a f = true ∧
      ∃ pre post, flags = pre ++ f :: post ∧ ∀ g ∈ pre, incident a g = false := by
  unfold owner
  cases eq : flags.find? (incident a) with
  | none =>
    obtain ⟨f, hf, he⟩ := ha
    exact False.elim (List.find?_eq_none.mp eq f hf he)
  | some f =>
    obtain ⟨h, pre, post, e, before⟩ := List.find?_eq_some_iff_append.mp eq
    exact ⟨f, by rw [e]; simp, rfl, h, pre, post, e, by simpa using before⟩

section Rows

variable [DecidableEq F]

def row (flags : List F) (incident : A → F → Bool) (w : A → Nat)
    (xs : List A) (f : F) : Nat :=
  total (fun a => if owner flags incident a = some f then w a else 0) xs

def budget (flags : List F) (incident : A → F → Bool) (w : A → Nat)
    (xs : List A) : Nat :=
  total (row flags incident w xs) flags

theorem single_owner (flags : List F) (nd : flags.Nodup) (f : F) (k : Nat) :
    total (fun g => if some f = some g then k else 0) flags =
    if f ∈ flags then k else 0 := by
  induction flags with
  | nil => simp [total]
  | cons g fs ih =>
    obtain ⟨ng, nf⟩ := List.nodup_cons.mp nd
    rw [total, ih nf]
    by_cases h : f = g
    · subst f
      simp [ng]
    · simp [h]

/-- Incidence at many flags still contributes exactly one copy. -/
theorem budget_exact (flags : List F) (nd : flags.Nodup) (incident : A → F → Bool)
    (w : A → Nat) (xs : List A) (hc : covered flags incident xs) :
    budget flags incident w xs = total w xs := by
  induction xs with
  | nil => exact total_zero flags
  | cons a xs ih =>
    obtain ⟨f, hf, own, _⟩ := first_incident flags incident a (hc a (by simp))
    have tail := ih (fun x hx => hc x (by simp [hx]))
    change total (fun g => (if owner flags incident a = some g then w a else 0) +
      row flags incident w xs g) flags = w a + total w xs
    rw [total_add, own, single_owner flags nd, if_pos hf, ← tail]
    rfl

/-- All incidences at f give an upper bound on the first-flag row. -/
theorem row_bound (flags : List F) (incident : A → F → Bool)
    (w : A → Nat) (xs : List A) (f : F) :
    row flags incident w xs f ≤ total (fun a => if incident a f then w a else 0) xs := by
  unfold row
  apply total_mono
  intro a
  by_cases h : owner flags incident a = some f
  · have yes : incident a f = true := List.find?_some h
    simp [h, yes]
  · simp [h]

end Rows

/-- All ordered choices of j corrections, including a single empty choice. -/
def choices (xs : List A) : Nat → List (List A)
  | 0 => [[]]
  | j+1 => xs.flatMap (fun a => (choices xs j).map (List.cons a))

def weight (w : A → Nat) : List A → Nat
  | [] => 1
  | a :: as => w a * weight w as

theorem weight_choices (xs : List A) (w : A → Nat) (j : Nat) :
    total (weight w) (choices xs j) = total w xs ^ j := by
  induction j with
  | zero => simp [choices, weight, total]
  | succ j ih =>
    have entry (a : A) : total (weight w) ((choices xs j).map (List.cons a)) =
        w a * total w xs ^ j := by
      rw [total_map]
      simp only [weight, Nat.mul_comm (w a), total_scale, ih]
    rw [choices, total_flatMap]
    simp only [entry, total_scale, Nat.pow_succ, Nat.mul_comm (total w xs)]

/-- hit a records that the complete support of the occurrence hits a fixed site. -/
def restrict (hit : A → Bool) (w : A → Nat) (a : A) : Nat :=
  if hit a then w a else 0

def points (hit : A → Bool) : List A → Nat
  | [] => 0
  | a :: as => (if hit a then 1 else 0) + points hit as

def marked (hit : A → Bool) (w : A → Nat) (as : List A) : Nat :=
  points hit as * weight w as

theorem has_point_le_marked (hit : A → Bool) (w : A → Nat) (as : List A) :
    restrict (fun xs => xs.any hit) (weight w) as ≤ marked hit w as := by
  have lower : (if as.any hit then 1 else 0) ≤ points hit as := by
    induction as with
    | nil => simp [points]
    | cons a as ih =>
      rw [List.any_cons, points]
      cases h : hit a <;> simp_all
  have h := Nat.mul_le_mul_right (weight w as) lower
  change (if as.any hit then weight w as else 0) ≤ points hit as * weight w as
  cases he : as.any hit
  · simp
  · rw [he] at h
    simpa using h

theorem mark_cons (hit : A → Bool) (w : A → Nat) (a : A) (as : List A) :
    marked hit w (a :: as) =
      weight w as * restrict hit w a + marked hit w as * w a := by
  simp only [marked, points, weight, Nat.add_mul, restrict]
  cases hit a <;> simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- Either mark the head or keep a mark on the suffix. -/
theorem pointed_rec (hit : A → Bool) (w : A → Nat) (xs : List A) (j : Nat) :
    total (marked hit w) (choices xs (j+1)) =
      total (restrict hit w) xs * (total w xs ^ j) +
      total w xs * total (marked hit w) (choices xs j) := by
  have entry (a : A) :
      total (marked hit w) ((choices xs j).map (List.cons a)) =
      restrict hit w a * (total w xs ^ j) +
      w a * total (marked hit w) (choices xs j) := by
    rw [total_map]
    simp only [mark_cons, total_add, total_scale, weight_choices]
    rw [Nat.mul_comm (restrict hit w a), Nat.mul_comm (w a)]
  rw [choices, total_flatMap]
  simp only [entry, total_add, total_scale]

theorem pointed_exact (hit : A → Bool) (w : A → Nat) (xs : List A) (j : Nat) :
    total (marked hit w) (choices xs (j+1)) =
       (j+1) * total w xs ^ j * total (restrict hit w) xs := by
  induction j with
  | zero =>
    rw [pointed_rec]
    simp [choices, total, marked, points]
  | succ j ih =>
    rw [pointed_rec, ih, Nat.add_mul (j+1), Nat.one_mul,
      Nat.add_mul ((j+1) * (total w xs ^ j.succ)), Nat.pow_succ (total w xs) j, Nat.add_comm]
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

theorem owner_power [DecidableEq F] (flags : List F) (nd : flags.Nodup)
    (incident : A → F → Bool) (w : A → Nat) (xs : List A)
    (hc : covered flags incident xs) (j : Nat) :
    total (weight w) (choices xs j) = budget flags incident w xs ^ j := by
  rw [budget_exact flags nd incident w xs hc, weight_choices]

/-- At least one hit, with no uniqueness assumption about the witnessing position. -/
theorem owner_hit_bound [DecidableEq F] (flags : List F) (nd : flags.Nodup)
    (incident : A → F → Bool) (hit : A → Bool) (w : A → Nat) (xs : List A)
    (hc : covered flags incident xs) (j : Nat) :
    total (restrict (fun as => as.any hit) (weight w)) (choices xs (j+1)) ≤
      (j+1) * budget flags incident w xs ^ j * budget flags incident (restrict hit w) xs := by
  rw [budget_exact flags nd incident w xs hc,
    budget_exact flags nd incident (restrict hit w) xs hc, ← pointed_exact]
  exact total_mono _ _ _ (has_point_le_marked hit w)

/-- Binary interleavings of two ordered lists. Each recursion chooses the
source of the next letter and keeps the order within each source. -/
def interleavings : Nat → Nat → List (List Bool)
  | 0, n => [List.replicate n false]
  | m+1, 0 => [List.replicate (m+1) true]
  | m+1, n+1 =>
    (interleavings m (n+1)).map (List.cons true) ++
    (interleavings (m+1) n).map (List.cons false)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

/-- Clearing denominators turns the exponential divisor of a merged list
into the product of the divisors on the two ordered sublists. -/
theorem interleaving_divisor (m n : Nat) :
    (interleavings m n).length * fact m * fact n = fact (m+n) := by
  induction m generalizing n with
  | zero => simp [interleavings, fact]
  | succ m ih =>
    induction n with
    | zero => simp [interleavings, fact]
    | succ n jh =>
      have a : (interleavings m (n+1)).length * fact (m+1) * fact (n+1) =
          (m+1) * fact (m+(n+1)) := by
        rw [← ih (n+1), fact.eq_2 m]
        ac_rfl
      have b : (interleavings (m+1) n).length * fact (m+1) * fact (n+1) =
          (n+1) * fact (m+1+n) := by
        rw [← jh, fact.eq_2 n]
        ac_rfl
      rw [interleavings, List.length_append, List.length_map, List.length_map,
        Nat.add_mul, Nat.add_mul, a, b, show m+(n+1) = m+1+n by omega, ← Nat.add_mul]
      exact (fact.eq_2 (m+1+n)).symm

end HardAttachment
