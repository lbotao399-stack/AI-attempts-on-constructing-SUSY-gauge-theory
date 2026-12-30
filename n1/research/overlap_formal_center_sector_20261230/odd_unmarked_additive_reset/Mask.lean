import Std

/-!
Finite additive identities for the positive correction exponent.
Reference constants, tensors and shifts are supplied by the A fit.
A test is its Boolean value on one fixed branch. Entries under a
false test may be filled arbitrarily where the formula is undefined.
All flags here are signed contributions before the forced mergers.
-/
namespace OddReset

class Entry (V : Type) extends Zero V, Add V, Sub V where
  comm (a b : V) : a + b = b + a
  assoc (a b c : V) : a + b + c = a + (b + c)
  addzero (a : V) : a + 0 = a
  cancel (a b : V) : a + b - b = a
  restore (a b : V) : a - b + b = a

class Scalar (V : Type) [Entry V] extends Mul V where
  addmul (a b c : V) : (a + b) * c = a * c + b * c
  muladd (a b c : V) : a * (b + c) = a * b + a * c

variable {V : Type} [Entry V]

instance : Std.Associative (α := V) (· + ·) := ⟨Entry.assoc⟩
instance : Std.Commutative (α := V) (· + ·) := ⟨Entry.comm⟩

theorem zero_add (x : V) : 0 + x = x := by rw [Entry.comm, Entry.addzero]

theorem sub_eq (a b c : V) : a - b = c ↔ a = c + b := by
  constructor
  · intro h
    rw [← h, Entry.restore]
  · intro h
    rw [h, Entry.cancel]

theorem sub_self (x : V) : x - x = 0 := (sub_eq ..).2 (zero_add x).symm

theorem sub_zero (x : V) : x - 0 = x := (sub_eq ..).2 (Entry.addzero x).symm

theorem add_sub (a b c : V) : a + (b - c) = a + b - c := by
  symm
  rw [sub_eq, Entry.assoc, Entry.restore]

theorem chain (a b c : V) : a - b + (b - c) = a - c := by
  rw [add_sub, Entry.restore]

theorem sub_both (a b c : V) : (a - c) - (b - c) = a - b := by
  rw [sub_eq, chain]

theorem add_both (a b c : V) : a + c - (b + c) = a - b := by
  rw [sub_eq, ← Entry.assoc, Entry.restore]

theorem sub_pair (a b c d : V) : a - b + (c - d) = a + c - (b + d) := by
  symm
  apply (sub_eq ..).2
  calc
    a + c = (a - b + b) + (c - d + d) := by rw [Entry.restore, Entry.restore]
    _ = _ := by ac_rfl

def mask (ok : Bool) (x : V) : V := if ok then x else 0

theorem mask_sub (ok : Bool) (x y : V) :
    mask ok (x - y) = mask ok x - mask ok y := by
  cases ok <;> simp [mask, sub_self]

/-- This also splits the raw z times the transported free stencil.
The term on the missed path enters with a plus sign. -/
theorem mask_split (ok : Bool) (x : V) : mask ok x + mask (!ok) x = x := by
  cases ok <;> simp [mask, zero_add, Entry.addzero]

theorem move_mask (old enlarged : Bool) (x : V) :
    mask enlarged x + (mask old x - mask enlarged x) = mask old x := by
  rw [Entry.comm, Entry.restore]

/-- Include Z in x, with the sign of the short stencil. The same
positions, spin signs and transports are used for its long copy. -/
def wavePair (s l : Bool) (x : V) : V := mask s x - mask l x

theorem wave_redistribution (s l : Bool) (x : V) :
    wavePair s l x + (mask l x - mask s x) = 0 := by
  rw [wavePair, chain, sub_self]

theorem wave_missed_long (x : V) : wavePair true false x = x ∧
    (mask false x - mask true x) = 0 - x := by
  simp [wavePair, mask, sub_zero]

/-- The short projected derivative of the unit stencil is minus
the kinetic tensor. Only A supplies Z. -/
theorem wave_readout (JA JB Z : V) (fit : Z = JA) :
    JA - Z = 0 ∧ JB - Z = JB - JA := by
  rw [fit, sub_self]
  exact ⟨rfl, rfl⟩

/-- One short A scalar placement on the chosen chart. The value f
may differ from its A counterpart. joint is the enlarged test for
the local difference and root is the small common clover test. -/
structure Label (V : Type) where
  old : Bool
  joint : Bool
  root : Bool
  f : V
  c : V
  h : V

def seen (i : Label V) : V := mask i.old i.f
def removed (i : Label V) : V := mask i.root i.h
def shortReg (i : Label V) : V := mask i.joint (i.f - i.c - i.h)

def shortFlag (i : Label V) : V :=
  (0 - mask (!i.old) i.c) +
  (mask i.old (i.f - i.c) - mask i.joint (i.f - i.c)) +
  (mask i.joint i.h - removed i)

theorem constant_split (old : Bool) (f c : V) :
    c + (0 - mask (!old) c) + mask old (f - c) = mask old f := by
  rw [add_sub, Entry.addzero, mask_sub]
  have t : c - mask (!old) c = mask old c := (sub_eq ..).2 (mask_split old c).symm
  rw [t, Entry.comm, Entry.restore]

theorem label_split (i : Label V) :
    seen i = i.c + (shortReg i + shortFlag i) + removed i := by
  symm
  calc
    i.c + (shortReg i + shortFlag i) + removed i =
        i.c + (0 - mask (!i.old) i.c) +
        ((shortReg i + ((mask i.joint i.h - removed i) + removed i)) +
         (mask i.old (i.f - i.c) - mask i.joint (i.f - i.c))) := by
      unfold shortFlag
      ac_rfl
    _ = seen i := by
      rw [Entry.restore, shortReg, mask_sub, Entry.restore, move_mask, constant_split, seen]

theorem label_all_good (i : Label V)
    (ho : i.old = true) (hj : i.joint = true) (hr : i.root = true) :
    shortFlag i = 0 := by
  simp [shortFlag, removed, ho, hj, hr, mask, sub_self, Entry.addzero]

/-- With a failed original test the extracted constant and any
still-present aligned clover are exactly repaid. No f is needed. -/
theorem label_failed (i : Label V) (ho : i.old = false) (hj : i.joint = false) :
    shortReg i = 0 ∧ shortFlag i = (0 - i.c) + (0 - removed i) := by
  simp [shortReg, shortFlag, ho, hj, mask, sub_self, Entry.addzero]

/-- One path atom. resp is the cover clover response, zero for
either higher correction. price is the actual clipped or selected
value, formula the unmasked value on the atom's original domain.
localOK and qOK include all tests for their respective placements. -/
structure Atom (V : Type) where
  root : Bool
  old : Bool
  localOK : Bool
  qOK : Bool
  resp : V
  formula : V
  price : V

def response (r : Atom V) : V := mask r.root r.resp
def masked (r : Atom V) : V := mask r.old r.formula
def localReg (r : Atom V) : V := mask r.localOK (r.resp - r.formula)
def localFlag (r : Atom V) : V :=
  (response r - mask r.localOK r.resp) +
  (mask r.localOK r.formula - masked r) + (masked r - r.price)
def qReg (r : Atom V) : V := mask r.qOK r.formula
def qFlag (r : Atom V) : V := (masked r - qReg r) + (r.price - masked r)

theorem local_split (r : Atom V) :
    localReg r + localFlag r = response r - r.price := by
  rw [localReg, mask_sub, localFlag, ← Entry.assoc, ← Entry.assoc,
    Entry.comm (_ - _) (response r - _), chain, chain, chain]

theorem q_split (r : Atom V) : qReg r + qFlag r = r.price := by
  rw [qFlag, ← Entry.assoc, Entry.comm (qReg _), Entry.restore,
    Entry.comm, Entry.restore]

theorem atom_all_good (r : Atom V) (hr : r.root = true) (ho : r.old = true)
    (hl : r.localOK = true) (hq : r.qOK = true) (hx : r.price = r.formula) :
    localFlag r = 0 ∧ qFlag r = 0 := by
  simp [localFlag, response, masked, qReg, qFlag, hr, ho, hl, hq, hx,
    mask, sub_self, Entry.addzero]

theorem atom_failed (r : Atom V)
    (hl : r.localOK = false) (hq : r.qOK = false) :
    localFlag r = response r - r.price ∧ qFlag r = r.price := by
  have a := local_split r
  have b := q_split r
  simp only [localReg, qReg, hl, hq, mask, Bool.false_eq_true, ↓reduceIte, zero_add] at a b
  exact ⟨a, b⟩

/-- Lists retain occurrences and multiplicities. -/
def total {T : Type} (xs : List T) (f : T → V) : V := (xs.map f).sum

theorem total_add {T : Type} (xs : List T) (f g : T → V) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total, Entry.addzero]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ac_rfl

theorem total_sub {T : Type} (xs : List T) (f g : T → V) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total, sub_self]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, sub_pair]

theorem label_sum (xs : List (Label V)) :
    total xs seen = total xs Label.c + (total xs shortReg + total xs shortFlag) +
      total xs removed := by
  rw [← total_add, ← total_add, ← total_add]
  exact congrArg (total xs) (funext label_split)

variable [Scalar V]

theorem sub_mul (a b c : V) : (a - b) * c = a * c - b * c := by
  symm
  rw [sub_eq, ← Scalar.addmul, Entry.restore]

theorem mul_sub (a b c : V) : a * (b - c) = a * b - a * c := by
  symm
  rw [sub_eq, ← Scalar.muladd, Entry.restore]

theorem mul_zero (a : V) : a * 0 = 0 := by
  have h := mul_sub a 0 0
  rw [sub_self, sub_self] at h
  exact h

theorem total_scale {T : Type} (xs : List T) (d : V) (f : T → V) :
    total xs (fun i => d * f i) = d * total xs f := by
  induction xs with
  | nil => simp [total, mul_zero]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Scalar.muladd]

def atomReg (d q : V) (r : Atom V) : V := d * localReg r + q * qReg r
def atomFlag (d q : V) (r : Atom V) : V := d * localFlag r + q * qFlag r

theorem atom_split (d q : V) (r : Atom V) :
    atomReg d q r + atomFlag d q r = d * (response r - r.price) + q * r.price := by
  calc
    _ = d * (localReg r + localFlag r) + q * (qReg r + qFlag r) := by
      rw [atomReg, atomFlag, Scalar.muladd, Scalar.muladd]
      ac_rfl
    _ = _ := by rw [local_split, q_split]

theorem atom_sum (d q : V) (rs : List (Atom V)) :
    total rs (atomReg d q) + total rs (atomFlag d q) =
      d * (total rs response - total rs Atom.price) + q * total rs Atom.price := by
  rw [← total_add, ← total_sub, ← total_scale, ← total_scale, ← total_add]
  exact congrArg (total rs) (funext (atom_split d q))

/-- Before the local reset, b = beta + u_g and t = u_f. The plus
term belongs to the input correction of reset and is counted once. -/
theorem fermion_shift (b t x : V) (rs : List (Atom V)) :
    x - b * total rs Atom.price =
      (x + (total rs (fun r => t * masked r) +
        total rs (fun r => t * (r.price - masked r)))) - (b + t) * total rs Atom.price := by
  rw [total_scale, total_scale, total_sub, ← Scalar.muladd, Entry.comm (total rs masked),
    Entry.restore, Scalar.addmul, add_both]

/-- R is the sum of the masked cover responses, H the sum of the
removed clovers, S the sum of actual prices. An unmatched H - dR
is kept with its sign. The loop row is unchanged in x. -/
theorem shift (x b d q S H R : V) :
    x + H - b * S =
      (x + (d * (R - S) + q * S) + (H - d * R)) - (b - d + q) * S := by
  rw [mul_sub, Scalar.addmul, sub_mul]
  have h : x + (d * R - d * S + q * S) + (H - d * R) =
      x + (H - d * R + (d * R - d * S)) + q * S := by ac_rfl
  rw [h, chain, add_both, add_sub, sub_both]

def mismatch (xs : List (Label V)) (rs : List (Atom V)) (d : V) : V :=
  total xs removed - d * total rs response

def correction (xs : List (Label V)) (rs : List (Atom V)) (d q tail : V) : V :=
  ((total xs shortReg + total rs (atomReg d q)) +
   (total xs shortFlag + total rs (atomFlag d q))) + mismatch xs rs d + tail

/-- b is beta-star. u includes the incoming scalar and the first
four scalar increments of reset (7). The fifth is the list of
reference constants. tail includes any separate unmatched records. -/
theorem reset (xs : List (Label V)) (rs : List (Atom V)) (u b d q tail : V) :
    u + total xs seen + tail - b * total rs Atom.price =
      (u + total xs Label.c) + correction xs rs d q tail -
        (b - d + q) * total rs Atom.price := by
  let x := u + total xs Label.c + (total xs shortReg + total xs shortFlag) + tail
  have h : u + total xs seen + tail = x + total xs removed := by
    rw [label_sum]
    unfold x
    ac_rfl
  rw [h, shift, ← atom_sum, correction, mismatch]
  apply congrArg (fun y => y - (b - d + q) * total rs Atom.price)
  unfold x
  ac_rfl

theorem aligned (xs : List (Label V)) (rs : List (Atom V)) (d : V)
    (h : total xs removed = d * total rs response) :
    mismatch xs rs d = 0 := by rw [mismatch, h, sub_self]

/-- Compare two lists using one A fit. Both actions and tails
may differ. Equality of the extracted sums suffices. -/
theorem common_difference (xs ys : List (Label V)) (rs ts : List (Atom V))
    (b d q a z : V) (hc : total ys Label.c = total xs Label.c) :
    (total ys seen + z - b * total ts Atom.price) -
    (total xs seen + a - b * total rs Atom.price) =
      (correction ys ts d q z - correction xs rs d q a) -
      (b - d + q) * (total ts Atom.price - total rs Atom.price) := by
  have hx := reset xs rs 0 b d q a
  have hy := reset ys ts 0 b d q z
  rw [zero_add, zero_add] at hx hy
  rw [hy, hx, hc, mul_sub]
  generalize total xs Label.c = C
  generalize correction ys ts d q z = B
  generalize correction xs rs d q a = A
  generalize (b - d + q) * total ts Atom.price = T
  generalize (b - d + q) * total rs Atom.price = R
  apply (sub_eq ..).2
  rw [sub_eq]
  calc
    C + B = C + ((B - A) - (T - R) + (T - R) + A) := by rw [Entry.restore, Entry.restore]
    _ = _ := by
      have e : T - R = T + (0 - R) := by rw [add_sub, Entry.addzero]
      have f : C + A - R = C + A + (0 - R) := by rw [add_sub, Entry.addzero]
      rw [e, f]
      ac_rfl

/-- q denotes d_q here. The fit is the A reading times its
denominator cleared. There is no assumed identity on the odd chart. -/
theorem gauge_readout (GA GB kA kB q : V) (fit : GA + q * kA = 0) :
    GB + q * kB = (GB - GA) + q * (kB - kA) := by
  rw [mul_sub, sub_pair, fit, sub_zero]

omit [Scalar V] in
theorem total_vanish {T : Type} (xs : List T) (f : T → V)
    (hf : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    change f x + total xs f = 0
    rw [hf x List.mem_cons_self, e, Entry.addzero]

/-- Evaluate one pair of affine directions on the reference germ.
In this theorem the entries themselves are the Hessian readings.
The three placement tests are shortness, separately from goodness.
Only the short placements need the response identities. -/
theorem short_hessian (xs : List (Label V)) (rs : List (Atom V)) (d q : V)
    (sl : Label V → Bool) (sr sq : Atom V → Bool)
    (hl : ∀ i ∈ xs, sl i = true → i.c = 0 ∧ i.f = i.h)
    (hr : ∀ r ∈ rs, sr r = true → r.resp = r.formula)
    (hq : ∀ r ∈ rs, sq r = false) :
    total xs (fun i => mask (sl i) (shortReg i)) +
      total rs (fun r => mask (sr r) (d * localReg r) + mask (sq r) (q * qReg r)) = 0 := by
  have hx : total xs (fun i => mask (sl i) (shortReg i)) = 0 := by
    apply total_vanish
    intro i hi
    cases e : sl i with
    | false => rfl
    | true =>
      obtain ⟨hc, hh⟩ := hl i hi e
      simp [mask, shortReg, hc, hh, sub_zero, sub_self]
  rw [hx, zero_add]
  apply total_vanish
  intro r h
  rw [hq r h]
  cases e : sr r with
  | false => exact Entry.addzero 0
  | true => simp [mask, localReg, hr r h e, sub_self, mul_zero, Entry.addzero]

/-- In the full sinusoidal Hessian test every enlarged atom is
included. Its q placement did not change the germ. The hypothesis
fit is the single reference equation. -/
theorem full_hessian (rs : List (Atom V)) (G k q : V)
    (good : ∀ r ∈ rs, r.qOK = true ∧ r.formula = r.price)
    (unit : total rs Atom.price = k) (fit : G + q * k = 0) :
    G + total rs (fun r => q * qReg r) = 0 := by
  have e : total rs qReg - total rs Atom.price = 0 := by
    rw [← total_sub]
    apply total_vanish
    intro r h
    obtain ⟨ht, he⟩ := good r h
    simp [qReg, mask, ht, he, sub_self]
  rw [sub_eq, zero_add, unit] at e
  rw [total_scale, e, fit]

end OddReset
