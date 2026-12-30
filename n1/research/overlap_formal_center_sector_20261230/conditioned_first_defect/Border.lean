import Std

/- Formal coefficients in a signed Leibniz expansion, with no
   regularity or invertibility assumption on the unmarked entries. -/
namespace Border

structure Laws (R : Type) [Zero R] [OfNat R 1] [Add R] [Mul R] : Prop where
  mul_zero : ∀ a : R, a * 0 = 0
  zero_mul : ∀ a : R, 0 * a = 0
  add_zero : ∀ a : R, a + 0 = a
  zero_add : ∀ a : R, 0 + a = a

variable {R : Type} [Zero R] [OfNat R 1] [Add R] [Mul R]

abbrev Series (R : Type) := Nat → R

def conv (a b : Series R) : Nat → R
  | 0 => a 0 * b 0
  | n+1 => a 0 * b (n+1) + conv (fun i => a (i+1)) b n

def Starts (a : Series R) (k : Nat) := ∀ i, i < k → a i = 0

theorem convolution (L : Laws R) (a b : Series R) (i j : Nat)
    (ha : Starts a i) (hb : Starts b j) :
    Starts (conv a b) (i+j) ∧ conv a b (i+j) = a i * b j := by
  have z (p : Series R) (k : Nat) (hk : k < j) : conv p b k = 0 := by
    induction k generalizing p with
    | zero => rw [conv,hb _ hk,L.mul_zero]
    | succ k ih => rw [conv,hb _ hk,L.mul_zero,ih _ (by omega),L.zero_add]
  induction i generalizing a with
  | zero =>
    rw [Nat.zero_add]
    refine ⟨z a, ?_⟩
    cases j with
    | zero => rfl
    | succ j => rw [conv,z _ j (by omega),L.add_zero]
  | succ i ih =>
    obtain ⟨hx,hy⟩ := ih (fun n => a (n+1)) (fun n hn => ha _ (by omega))
    have hz := ha 0 (by omega)
    constructor
    · intro n hn
      cases n with
      | zero => rw [conv,hz,L.zero_mul]
      | succ n => rw [conv,hz,L.zero_mul,L.zero_add,hx n (by omega)]
    · rw [Nat.succ_add,conv,hz,L.zero_mul,L.zero_add,hy]

structure Entry (R : Type) [Zero R] where
  val : Series R
  delay : Nat
  prior : ∀ i, i < delay → val i = 0

def terms : List (Entry R) → Series R
  | [] => fun i => if i = 0 then 1 else 0
  | a::xs => conv a.val (terms xs)

def order : List (Entry R) → Nat
  | [] => 0
  | a::xs => a.delay + order xs

def initial : List (Entry R) → R
  | [] => 1
  | a::xs => a.val a.delay * initial xs

theorem product (L : Laws R) (xs : List (Entry R)) :
    Starts (terms xs) (order xs) ∧ terms xs (order xs) = initial xs := by
  induction xs with
  | nil => exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),rfl⟩
  | cons x xs ih =>
    obtain ⟨h,g⟩ := convolution L x.val (terms xs) x.delay (order xs) x.prior ih.1
    rw [ih.2] at g
    exact ⟨h,g⟩

theorem wrongColumn (L : Laws R) (xs : List (Entry R)) (x : Entry R)
    (hx : x ∈ xs) (h : x.val x.delay = 0) : initial xs = 0 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst y
      rw [initial,h,L.zero_mul]
    · rw [initial,ih e,L.mul_zero]

abbrev Word (R : Type) [Zero R] := R × List (Entry R)

def readAt (n : Nat) : List (Word R) → R
  | [] => 0
  | (s,xs)::ys => s * terms xs n + readAt n ys

def diagonal : List (Word R) → R
  | [] => 0
  | (s,xs)::ys => s * initial xs + diagonal ys

theorem leading (L : Laws R) (n : Nat) (ws : List (Word R))
    (h : ∀ w ∈ ws, order w.2 = n) :
    Starts (fun k => readAt k ws) n ∧ readAt n ws = diagonal ws := by
  induction ws with
  | nil => exact ⟨fun _ _ => rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨s,xs⟩ := w
    have e : order xs = n := h (s,xs) (by simp)
    obtain ⟨p,q⟩ := product L xs
    rw [e] at p q
    obtain ⟨u,v⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    constructor
    · intro i hi
      change readAt i _ = 0
      have g : readAt i ws = 0 := u i hi
      rw [readAt,p i hi,L.mul_zero,g,L.zero_add]
    · rw [readAt,q,v,diagonal]

end Border
