import Std

namespace SliceCharge

/-- Real charges are cleared by a common denominator divisible by 30.
A single axis has one masked incidence. A double axis has two. -/
theorem manyFixed (D s a d f u v : Nat)
    (hn : f + d = 8) (hd : s + 2*a = d) (hs : s ≤ f)
    (hf : 2 ≤ f) (hu : f*u ≤ s*D) (hv : 2*v ≤ a*D) :
    3*(u+v) ≤ d*D := by
  have hd' : s*D + 2*(a*D) = d*D := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, hd]
  by_cases h : f = 2
  · subst f
    have : s ≤ a := by omega
    have := Nat.mul_le_mul_right D this
    omega
  · have := Nat.le_trans (Nat.mul_le_mul_right u (show 3 ≤ f by omega)) hu
    omega

theorem leaf (D u v w x : Nat) (hu : u ≤ D) (hv : 2*v ≤ D)
    (hw : 5*w ≤ 2*D) (hx : 5*x ≤ 2*D) : 3*(u+v+w+x) ≤ 7*D := by
  omega

theorem treeCost (n e₁ e₂ e₃ e₄ a b c d : Nat)
    (ht : e₁ + e₂ + e₃ + e₄ + 1 = n)
    (ha : a ≤ e₁+2) (hb : b ≤ e₂+2)
    (hc : c ≤ e₃+2) (hd : d ≤ e₄+2) :
    3*(a+b+c+d) ≤ 3*8 + (6*n+2) := by
  omega

def total (xs : List Nat) : Nat := xs.foldr (· + ·) 0

theorem chargeSum (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, b ≤ x) :
    xs.length * b ≤ total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change (xs.length+1)*b ≤ x + total xs
    rw [Nat.succ_mul]
    omega

theorem search (xs : List Nat) (m p : Nat)
    (hn : xs.length = 8) (hs : 3*total xs ≤ 24*p + 2*m) :
    ∃ b ∈ xs, 12*b ≤ 12*p + m := by
  by_cases h : ∃ b ∈ xs, 12*b ≤ 12*p + m
  · exact h
  · have hc : ∀ b ∈ xs, (12*p+m)/12+1 ≤ b := by
      intro b hb
      have hbad : ¬ 12*b ≤ 12*p + m := fun he => h ⟨b,hb,he⟩
      omega
    have hh := chargeSum xs _ hc
    rw [hn] at hh
    omega

/-- d counts the free coordinates in the denominator. b counts
the face replacements in the numerator. -/
theorem exponent (d b p losses m : Nat)
    (hd : d+p=m) (hb : b+losses=m) (h : 12*losses ≤ 12*p+m) :
    12*d ≤ 12*b + m := by
  omega

/-- 4 + (3/2)(10/12) − 144/25 in hundredths. -/
theorem margin (n x : Nat) (h : 12*x ≤ 10*n) :
    100*4*n + 150*x + 51*n ≤ 576*n := by omega

end SliceCharge
