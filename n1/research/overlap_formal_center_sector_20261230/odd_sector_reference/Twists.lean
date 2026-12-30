import Std

/-!
Finite sign and norm argument for the odd period classes. The labels
0,1,2,3,4 denote the identity quaternion and the four wrap holonomies.
The coefficients are in an abstract nonnegative additive scale.
The dimension-four dependence, metric interpretation and plaquette
transport are supplied in the accompanying mathematical argument.
-/

namespace Twists

abbrev Label := Fin 5

/-- Six binary periods in the order 12,13,14,23,24,34. -/
structure Flux where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def Flux.odd (s : Flux) : Bool :=
  xor (xor (s.a && s.f) (s.b && s.e)) (s.c && s.d)

def Flux.sig (s : Flux) (i j : Label) : Bool := match i.val,j.val with
  | 1,2 | 2,1 => s.a
  | 1,3 | 3,1 => s.b
  | 1,4 | 4,1 => s.c
  | 2,3 | 3,2 => s.d
  | 2,4 | 4,2 => s.e
  | 3,4 | 4,3 => s.f
  | _,_ => false

/-- An assignment of one comparison column to each wrap row, in order. -/
structure Four where
  a : Label
  b : Label
  c : Label
  d : Label

def Four.cols (p : Four) := [p.a,p.b,p.c,p.d]

def others : Label → Four
  | 0 => ⟨1,2,3,4⟩
  | 1 => ⟨0,2,3,4⟩
  | 2 => ⟨0,1,3,4⟩
  | 3 => ⟨0,1,2,4⟩
  | _ => ⟨0,1,2,3⟩

def sixWays (i a b c : Label) : List Four :=
  [⟨i,a,b,c⟩, ⟨i,a,c,b⟩, ⟨i,b,a,c⟩, ⟨i,b,c,a⟩, ⟨i,c,a,b⟩, ⟨i,c,b,a⟩]

def choices (j : Label) : List Four :=
  let p := others j
  sixWays p.a p.b p.c p.d ++ sixWays p.b p.a p.c p.d ++
    sixWays p.c p.a p.b p.d ++ sixWays p.d p.a p.b p.c

def separates (s : Flux) (j : Label) (p : Four) : Bool :=
  (s.sig 1 j != s.sig 1 p.a) && (s.sig 2 j != s.sig 2 p.b) &&
  (s.sig 3 j != s.sig 3 p.c) && (s.sig 4 j != s.sig 4 p.d)

def witness (s : Flux) (j : Label) : Option Four :=
  (choices j).find? (separates s j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem witness_exists (s : Flux) (h : s.odd = true) :
    ∀ j : Label, (witness s j).isSome = true := by
  revert h
  obtain ⟨a,b,c,d,e,f⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem choices_perm :
    ∀ j : Label, ∀ p ∈ choices j, p.cols.Perm (others j).cols := by
  decide

theorem assignment (s : Flux) (h : s.odd = true) (j : Label) :
    ∃ p : Four, p.cols.Perm (others j).cols ∧ separates s j p = true := by
  have ht := witness_exists s h j
  unfold witness at ht
  cases hw : (choices j).find? (separates s j) with
  | none => simp [hw] at ht
  | some p =>
    exact ⟨p,choices_perm j p (List.mem_of_find?_eq_some hw),List.find?_some hw⟩

/-- The nonnegative additive scale. No multiplication or field is needed. -/
class Amount (R : Type) extends Zero R, Add R, LE R where
  zadd : ∀ a : R, 0 + a = a
  comm : ∀ a b : R, a + b = b + a
  assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  nonneg : ∀ a : R, 0 ≤ a
  mono : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d
  halve : ∀ {a b : R}, a + a ≤ b + b → a ≤ b

open Amount
variable {R : Type} [Amount R]

local instance : Std.Associative ((· + ·) : R → R → R) := ⟨assoc⟩
local instance : Std.Commutative ((· + ·) : R → R → R) := ⟨comm⟩

theorem addz (a : R) : a + 0 = a := (comm a 0).trans (zadd a)

def total (p : Four) (f : Label → R) : R := f p.a + f p.b + f p.c + f p.d

theorem total_le (p : Four) (f g : Label → R)
    (a : f p.a ≤ g p.a) (b : f p.b ≤ g p.b)
    (c : f p.c ≤ g p.c) (d : f p.d ≤ g p.d) :
    total p f ≤ total p g := mono (mono (mono a b) c) d

theorem sum_perm {l l' : List R} (he : l.Perm l') : l.sum = l'.sum := by
  induction he with
  | nil => rfl
  | cons i _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem total_eq (p q : Four) (h : p.cols.Perm q.cols) (f : Label → R) :
    total p f = total q f := by
  have ht := sum_perm (h.map f)
  simpa only [Four.cols, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    addz, total, assoc] using ht

def rows : Four := ⟨1,2,3,4⟩

def charge (E : Label → Label → R) (j : Label) (p : Four) : R :=
  (E 1 j + E 1 p.a) + (E 2 j + E 2 p.b) + (E 3 j + E 3 p.c) + (E 4 j + E 4 p.d)

def pairs (E : Label → Label → R) : R :=
  E 1 2 + E 1 3 + E 1 4 + E 2 3 + E 2 4 + E 3 4

structure Errors (E : Label → Label → R) (ε : R) : Prop where
  id_col : ∀ i, E i 0 = 0
  diag : ∀ i, E i i = 0
  symm : ∀ i j, E i j = E j i
  cap : ∀ i j, E i j ≤ ε

theorem row_sum {E : Label → Label → R} {ε : R} (h : Errors E ε) :
    total rows (fun i => total rows (E i)) = pairs E + pairs E := by
  change (E 1 1 + E 1 2 + E 1 3 + E 1 4) + (E 2 1 + E 2 2 + E 2 3 + E 2 4) +
    (E 3 1 + E 3 2 + E 3 3 + E 3 4) + (E 4 1 + E 4 2 + E 4 3 + E 4 4) = _
  simp only [total, rows, pairs, h.diag, addz, zadd, h.symm 2 1, h.symm 3 1,
    h.symm 4 1, h.symm 3 2, h.symm 4 2, h.symm 4 3]
  ac_rfl

def labels : List Label := [0,1,2,3,4]

theorem pick_two : ∀ j k : Label, j ≠ k →
    (j :: k :: ((labels.erase j).erase k)).Perm labels := by decide +kernel

theorem two_le {f : Label → R} (h0 : f 0 = 0) {j k : Label} (hne : j ≠ k) :
    f j + f k ≤ total rows f := by
  have h := sum_perm ((pick_two j k hne).map f)
  simp only [List.map_cons, List.sum_cons] at h
  have hs : (labels.map f).sum = total rows f := by
    simp only [labels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h0, zadd, addz, rows, total, assoc]
  rw [← hs, ← h, ← assoc]
  have ht := mono (refl (f j + f k)) (nonneg ((((labels.erase j).erase k).map f).sum))
  rw [addz] at ht
  exact ht

theorem charge_pairs {E : Label → Label → R} {ε : R} (h : Errors E ε)
    {s : Flux} {j : Label} {p : Four} (hs : separates s j p = true) :
    charge E j p ≤ pairs E + pairs E := by
  simp only [separates, Bool.and_eq_true, bne_iff_ne] at hs
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hs
  rw [← row_sum h]
  exact mono (mono (mono
    (two_le (h.id_col 1) (fun hx => ha (congrArg (s.sig 1) hx)))
    (two_le (h.id_col 2) (fun hx => hb (congrArg (s.sig 2) hx))))
    (two_le (h.id_col 3) (fun hx => hc (congrArg (s.sig 3) hx))))
    (two_le (h.id_col 4) (fun hx => hd (congrArg (s.sig 4) hx)))

def firstCap (ε : R) (j i : Label) : R :=
  if j = 0 ∨ i = j then 0 else ε

def nextCap (ε : R) (k : Label) : R :=
  if k = 0 then 0 else ε

def thrice (a : R) := a + a + a

theorem count_charge (ε : R) (j : Label) :
    total rows (firstCap ε j) + total (others j) (nextCap ε) ≤
      thrice ε + thrice ε := by
  have hid : ε + ε + ε + ε ≤ thrice ε + thrice ε := by
    have h : ε + ε ≤ thrice ε := by
      have t := mono (refl (ε + ε)) (nonneg ε)
      rw [addz] at t
      exact t
    rw [assoc (ε + ε) ε ε]
    exact mono h h
  have hj := (by decide : ∀ j : Label, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) j
  rcases hj with h|h|h|h|h <;> subst j <;>
    simp [total,rows,others,firstCap,nextCap,zadd,addz] <;> first | exact hid | exact refl _

theorem charge_cap {E : Label → Label → R} {ε : R} (h : Errors E ε)
    {j : Label} {p : Four} (hp : p.cols.Perm (others j).cols) :
    charge E j p ≤ thrice ε + thrice ε := by
  have hf (i : Label) : E i j ≤ firstCap ε j i := by
    unfold firstCap
    split
    · rename_i h'
      rcases h' with rfl|rfl
      · rw [h.id_col]; exact refl _
      · rw [h.diag]; exact refl _
    · exact h.cap _ _
  have hn (i k : Label) : E i k ≤ nextCap ε k := by
    unfold nextCap
    split
    · subst k; rw [h.id_col]; exact refl _
    · exact h.cap _ _
  have hx := mono (mono (mono (mono (hf 1) (hn 1 p.a)) (mono (hf 2) (hn 2 p.b)))
    (mono (hf 3) (hn 3 p.c))) (mono (hf 4) (hn 4 p.d))
  apply trans hx
  have ht := count_charge ε j
  rw [← total_eq p (others j) hp] at ht
  refine trans ?_ ht
  change _ ≤
    (firstCap ε j 1 + firstCap ε j 2 + firstCap ε j 3 + firstCap ε j 4) +
    (nextCap ε p.a + nextCap ε p.b + nextCap ε p.c + nextCap ε p.d)
  have hm (a b : R) (he : a = b) : a ≤ b := he ▸ refl b
  apply hm
  ac_rfl

/-- Any bounded Gram row is controlled by the two error budgets. -/
theorem gram_budget {E : Label → Label → R} {ε : R} (h : Errors E ε)
    {s : Flux} (hs : s.odd = true) (j : Label) (g : Label → R)
    (sep : ∀ i k, s.sig i j ≠ s.sig i k → g k + g k ≤ E i j + E i k) :
    total (others j) g ≤ pairs E ∧ total (others j) g ≤ thrice ε := by
  obtain ⟨p,hp,hm⟩ := assignment s hs j
  have ha := charge_pairs h hm
  have hb := charge_cap h hp
  simp only [separates, Bool.and_eq_true, bne_iff_ne] at hm
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hm
  have hc : total p g + total p g ≤ charge E j p := by
    have hm' := mono (mono (mono (sep 1 p.a h₁) (sep 2 p.b h₂))
      (sep 3 p.c h₃)) (sep 4 p.d h₄)
    refine trans ?_ hm'
    have hr (a b : R) (he : a = b) : a ≤ b := he ▸ refl b
    apply hr
    unfold total
    ac_rfl
  rw [← total_eq p (others j) hp]
  exact ⟨halve (trans hc ha), halve (trans hc hb)⟩

/-- Interpret X as the unit three-sphere and Y as the signed scalars.
The two-column Lipschitz law follows from Cauchy–Schwarz on unit columns. -/
structure Geometry (X Y R : Type) [Add Y] [Amount R] where
  dot : X → X → Y
  chord : X → X → R
  gap : Y → Y → R
  mag : Y → R
  antipode : X → X
  opposite : Y → Y
  flip_left : ∀ x y, dot (antipode x) y = opposite (dot x y)
  flip_right : ∀ x y, dot x (antipode y) = opposite (dot x y)
  twice : ∀ z, gap z (opposite z) = mag z + mag z
  lipschitz : ∀ x y u v, gap (dot x y) (dot u v) ≤ chord x u + chord y v
  triangle : ∀ a b, mag (a + b) ≤ mag a + mag b

variable {X Y : Type} [Add Y] (G : Geometry X Y R)

def Geometry.signed (b : Bool) (x : X) : X := if b then G.antipode x else x

theorem signed_gap (x y : X) (b c : Bool) (h : b ≠ c) :
    G.gap (G.dot x y) (G.dot (G.signed b x) (G.signed c y)) =
      G.mag (G.dot x y) + G.mag (G.dot x y) := by
  cases b <;> cases c <;> first | contradiction |
    simp only [Geometry.signed, Bool.false_eq_true, ↓reduceIte,
      G.flip_left, G.flip_right, G.twice]

/-- For each i, act i is conjugation by the ith wrap. -/
structure Transport (s : Flux) (q : Label → X) (act : Label → X → X)
    (E : Label → Label → R) : Prop where
  invariant : ∀ i x y, G.dot (act i x) (act i y) = G.dot x y
  residual : ∀ i j, G.chord (act i (q j)) (G.signed (s.sig i j) (q j)) ≤ E i j

variable {s : Flux} {q : Label → X} {act : Label → X → X} {E : Label → Label → R}

theorem two_columns (t : Transport G s q act E)
    (i j k : Label) (hne : s.sig i j ≠ s.sig i k) :
    G.mag (G.dot (q j) (q k)) + G.mag (G.dot (q j) (q k)) ≤ E i j + E i k := by
  have ht := G.lipschitz (act i (q j)) (act i (q k))
    (G.signed (s.sig i j) (q j)) (G.signed (s.sig i k) (q k))
  rw [t.invariant, signed_gap G _ _ _ _ hne] at ht
  exact trans ht (mono (t.residual i j) (t.residual i k))

/-- Given a nonzero relation between the five unit vectors, choose
a coefficient of largest modulus at j. Scale it to one, dot with
q j, and take the other four terms for u. Their sum has modulus one.
This is the input from real dimension four. -/
structure Relation (q : Label → X) (unit : R) where
  j : Label
  u : Label → Y
  normalized :
    let p := others j
    G.mag (u p.a + u p.b + u p.c + u p.d) = unit
  bounded : ∀ k, G.mag (u k) ≤ G.mag (G.dot (q j) (q k))

theorem dependent_row {unit : R} (w : Relation G q unit) :
    unit ≤ total (others w.j) (fun k => G.mag (G.dot (q w.j) (q k))) := by
  let p := others w.j
  have hu : G.mag (w.u p.a + w.u p.b + w.u p.c + w.u p.d) = unit := w.normalized
  have h₁ := trans (G.triangle (w.u p.a) (w.u p.b))
    (mono (w.bounded p.a) (w.bounded p.b))
  have h₂ := trans (G.triangle (w.u p.a + w.u p.b) (w.u p.c))
    (mono h₁ (w.bounded p.c))
  have h₃ := trans (G.triangle (w.u p.a + w.u p.b + w.u p.c) (w.u p.d))
    (mono h₂ (w.bounded p.d))
  rw [hu] at h₃
  exact h₃

/-- At a single base point the six residuals sum to at least one
and their common upper bound is at least one third. -/
theorem obstruction {ε unit : R} (hs : s.odd = true) (h : Errors E ε)
    (t : Transport G s q act E) (w : Relation G q unit) :
    unit ≤ pairs E ∧ unit ≤ thrice ε := by
  have hrow := dependent_row G w
  have hb := gram_budget h hs w.j (fun k => G.mag (G.dot (q w.j) (q k)))
    (fun i k => two_columns G t i w.j k)
  exact ⟨trans hrow hb.1, trans hrow hb.2⟩

/-- Signed triangle estimate for a finite sequence of adjacent path swaps.
The step costs are the corrected face chords, in the actual swap order. -/
structure SignLaw : Prop where
  self : ∀ x, G.chord x x = 0
  triangle : ∀ x y z, G.chord x z ≤ G.chord x y + G.chord y z
  equiv : ∀ b x y, G.chord (G.signed b x) (G.signed b y) = G.chord x y
  compose : ∀ a b x, G.signed a (G.signed b x) = G.signed (xor a b) x

def parity (sign : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (parity sign n) (sign n)

def budget (cost : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => budget cost n + cost n

theorem path_bound (h : SignLaw G) (walk : Nat → X) (sign : Nat → Bool)
    (cost : Nat → R) (N : Nat)
    (steps : ∀ k, k < N → G.chord (walk k) (G.signed (sign k) (walk (k+1))) ≤ cost k) :
    G.chord (walk 0) (G.signed (parity sign N) (walk N)) ≤ budget cost N := by
  induction N with
  | zero =>
    change G.chord (walk 0) (walk 0) ≤ 0
    rw [h.self]
    exact refl _
  | succ n ih =>
    rw [parity, ← h.compose, budget]
    refine trans (h.triangle _ (G.signed (parity sign n) (walk n)) _) ?_
    rw [h.equiv]
    exact mono (ih (fun k hk => steps k (by omega))) (steps n (by omega))

theorem budget_le (cost : Nat → R) (N : Nat) (τ : R)
    (cap : ∀ k, k < N → cost k ≤ τ) :
    budget cost N ≤ budget (fun _ => τ) N := by
  induction N with
  | zero => exact refl _
  | succ n ih =>
    exact mono (ih (fun k hk => cap k (by omega))) (cap n (by omega))

/-- For a pair of wraps, swapping the two strings of n steps gives
n² adjacent swaps. The caller supplies those paths and the endpoint
identity (right multiplication preserves chord). -/
structure Square (n : Nat) (b : Bool) (e τ : R) where
  walk : Nat → X
  sign : Nat → Bool
  cost : Nat → R
  period : parity sign (n*n) = b
  endpoint : e = G.chord (walk 0) (G.signed b (walk (n*n)))
  step : ∀ k, k < n*n → G.chord (walk k) (G.signed (sign k) (walk (k+1))) ≤ cost k
  cap : ∀ k, k < n*n → cost k ≤ τ

theorem square_bound (h : SignLaw G) {n : Nat} {b : Bool} {e τ : R}
    (sq : Square G n b e τ) :
    e ≤ budget sq.cost (n*n) ∧ e ≤ budget (fun _ => τ) (n*n) := by
  have ht := path_bound G h sq.walk sq.sign sq.cost (n*n) sq.step
  rw [sq.period, ← sq.endpoint] at ht
  exact ⟨ht,trans ht (budget_le _ _ _ sq.cap)⟩

/-- With dummy zero costs for the identity and diagonal, the endpoint
bounds give the six-plane sum and maximum-face consequences at once. -/
theorem face_obstruction {n : Nat} {unit τ : R} (hs : s.odd = true)
    (t : Transport G s q act E) (w : Relation G q unit) (h : SignLaw G)
    (id_col : ∀ i, E i 0 = 0) (diag : ∀ i, E i i = 0)
    (symm : ∀ i j, E i j = E j i)
    (sq : ∀ i j, Square G n (s.sig i j) (E i j) τ) :
    unit ≤ pairs (fun i j => budget (sq i j).cost (n*n)) ∧
    unit ≤ thrice (budget (fun _ => τ) (n*n)) := by
  have hr (i j : Label) := square_bound G h (sq i j)
  have he : Errors E (budget (fun _ => τ) (n*n)) :=
    ⟨id_col,diag,symm,fun i j => (hr i j).2⟩
  obtain ⟨h₁,h₂⟩ := obstruction G hs he t w
  exact ⟨trans h₁ (mono (mono (mono (mono (mono (hr 1 2).1 (hr 1 3).1)
    (hr 1 4).1) (hr 2 3).1) (hr 2 4).1) (hr 3 4).1), h₂⟩

end Twists
