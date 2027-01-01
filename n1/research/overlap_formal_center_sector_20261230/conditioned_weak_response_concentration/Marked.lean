import Std

namespace MarkedPatch

/-- Trace C_R P ≤ q + err, q² ≤ (Tr C_R P)(Tr C_R S).
A leakage ≤ half the reference trace loses at most a factor four. -/
theorem leakage (p q err a : Nat)
    (expand : p ≤ q + err) (cauchy : q*q ≤ p*a) (small : 2*err ≤ p) :
    p ≤ 4*a := by
  by_cases h : 0 < p
  · apply Nat.le_of_mul_le_mul_left _ h
    calc
      p*p ≤ (2*q)*(2*q) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*(q*q) := Nat.mul_mul_mul_comm 2 q 2 q
      _ ≤ 4*(p*a) := Nat.mul_le_mul_left 4 cauchy
      _ = p*(4*a) := Nat.mul_left_comm _ _ _
  · omega

/-- A detector forces both a site weight and an unscaled hard determinant
when their product clears the reference threshold. -/
theorem detect (d τ f c l : Nat) (hτ : τ ≤ d) (hf : f ≤ c)
    (h : 0 < l) (det : l*(c*c) ≤ τ*(f*f)) (nonzero : 0 < c) :
    l ≤ τ ∧ l*(c*c) ≤ d*(f*f) ∧ 0 < f := by
  have sq := Nat.mul_pos nonzero nonzero
  have hh := Nat.le_trans det (Nat.mul_le_mul_left τ (Nat.mul_le_mul hf hf))
  have h1 := Nat.le_of_mul_le_mul_right hh sq
  have h2 := Nat.le_trans det (Nat.mul_le_mul_right _ hτ)
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos h sq) det
  refine ⟨h1,h2,?_⟩
  by_cases hf' : f = 0
  · simp [hf'] at pos
  · omega

/-- Each entry is a site weight, a squared kernel cost and a flag
that the determinant comparison passed, respectively. -/
abbrev Entry := Nat × Nat × Bool

def kept (a : Nat) (e : Entry) : Bool := e.2.2 && decide (e.2.1 ≤ a)

def count (p : Entry → Bool) : List Entry → Nat
  | [] => 0
  | e :: es => (if p e then 1 else 0) + count p es

def total (p : Entry → Nat) : List Entry → Nat
  | [] => 0
  | e :: es => p e + total p es

theorem discard (a : Nat) (es : List Entry) :
    a * count (fun e => e.2.2) es ≤
      total (fun e => e.2.1) es + a * count (kept a) es := by
  induction es with
  | nil => simp [count, total]
  | cons e es ih =>
    rcases e with ⟨w,c,flag⟩
    rw [count, count, total, Nat.mul_add, Nat.mul_add]
    cases flag <;> by_cases h : c ≤ a <;> simp [kept, h] <;> omega

theorem weight (a l : Nat) (es : List Entry)
    (cert : ∀ e ∈ es, e.2.2 = true → l ≤ e.1) :
    l * count (kept a) es ≤
      total (fun e => if kept a e then e.1 else 0) es := by
  induction es with
  | nil => simp [count, total]
  | cons e es ih =>
    rw [count, total, Nat.mul_add]
    apply Nat.add_le_add _ (ih (fun y hy => cert y (List.mem_cons_of_mem _ hy)))
    cases h : kept a e
    · simp
    · have he : e.2.2 = true := by simp [kept] at h; exact h.1
      simpa using cert e (by simp) he

/-- Common successful centers after the sparse response exclusion.
A single count works at every cut and for all the tested velocities. -/
theorem sites (a l m : Nat) (es : List Entry)
    (cert : ∀ e ∈ es, e.2.2 = true → l ≤ e.1)
    (ha : 0 < a) (many : 3*m ≤ count (fun e => e.2.2) es)
    (cost : total (fun e => e.2.1) es ≤ a*m) :
    2*m ≤ count (kept a) es ∧
      l*(2*m) ≤ total (fun e => if kept a e then e.1 else 0) es := by
  have h := Nat.le_trans (Nat.mul_le_mul_left a many) (discard a es)
  rw [Nat.mul_left_comm a 3 m] at h
  have hk : 2*m ≤ count (kept a) es := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [Nat.mul_left_comm a 2 m]
    omega
  exact ⟨hk, Nat.le_trans (Nat.mul_le_mul_left l hk) (weight a l es cert)⟩

end MarkedPatch
