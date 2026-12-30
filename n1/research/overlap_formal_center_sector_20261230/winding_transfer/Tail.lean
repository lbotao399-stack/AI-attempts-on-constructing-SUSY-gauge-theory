import Std

/-!
Finite downward induction on a guarded mismatch estimate.
In units of 1/H, integers e j and α j represent the mismatch and the
source prefactor. Multiplication by loss B (m j) clears B^(-2 m_j).
All bounds are for the nominated finite window only.
-/
namespace WindingTail

def loss (B m : Nat) := B^(2*m)

def load (B : Nat) (m e : Nat → Nat) (j : Nat) := loss B (m j) * e j

/-- A scale gap g absorbs a possibly expansive mismatch coefficient K. -/
theorem absorption (B K g m m' : Nat) (hb : 2 ≤ B)
    (hk : 2*K ≤ loss B g) (gap : m+g ≤ m') :
    2*K * loss B m ≤ loss B m' := by
  calc
    _ ≤ loss B g * loss B m := Nat.mul_le_mul_right _ hk
    _ = B^(2*(m+g)) := by rw [loss, loss, ← Nat.pow_add, Nat.mul_add, Nat.add_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 gap)

/-- The principal estimate may require the next input to be small. -/
theorem oneStep (B K g A m m' x y a : Nat) (hb : 2 ≤ B)
    (hk : 2*K ≤ loss B g) (gap : m+g ≤ m') (ha : a ≤ A)
    (input : loss B m * x ≤ loss B m * (K*y) + a) :
    2 * (loss B m * x) ≤ loss B m' * y + 2*A := by
  calc
    _ ≤ 2 * (loss B m * (K*y) + a) := Nat.mul_le_mul_left _ input
    _ = (2*K * loss B m) * y + 2*a := by rw [Nat.mul_add]; ac_rfl
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (absorption _ _ _ _ _ hb hk gap))
      (Nat.mul_le_mul_left _ ha)

/-- Finite geometric estimate. For a zero terminal load the exact right
factor is 2 A (1 - 2^(-d)), including d = 0. -/
theorem guarded (f : Nat → Nat) (A s d : Nat) (terminal : f (s+d) ≤ 2*A)
    (step : ∀ j, s ≤ j → j < s+d → f (j+1) ≤ 2*A → 2*f j ≤ f (j+1) + 2*A) :
    f s ≤ 2*A ∧ 2^d * f s + 2*A ≤ f (s+d) + 2^d * (2*A) := by
  induction d generalizing s with
  | zero => exact ⟨terminal, by simp⟩
  | succ d ih =>
    have he : s+1+d = s+(d+1) := by omega
    obtain ⟨hz, hp⟩ := ih (s+1) (by rwa [he])
      (fun j hj ht => step j (by omega) (by omega))
    rw [he] at hp
    have hs := step s (Nat.le_refl _) (by omega) hz
    have hmul := Nat.mul_le_mul_left (2^d) hs
    rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm (2^d) 2 (2*A)]
    omega

/-- Denominator-cleared transfer from scale s+d back to s.
The source envelope A can be chosen separately for each starting scale s. -/
theorem transfer (B K g A s d : Nat) (m e α : Nat → Nat)
    (hb : 2 ≤ B) (hk : 2*K ≤ loss B g)
    (terminal : load B m e (s+d) ≤ 2*A)
    (data : ∀ j, s ≤ j → j < s+d → m j + g ≤ m (j+1) ∧ α j ≤ A ∧
      (load B m e (j+1) ≤ 2*A → load B m e j ≤ loss B (m j) * (K * e (j+1)) + α j)) :
    load B m e s ≤ 2*A ∧
      2^d * load B m e s + 2*A ≤ load B m e (s+d) + 2^d * (2*A) := by
  apply guarded _ _ _ _ terminal
  intro j h₁ h₂ h
  obtain ⟨gap, ha, bound⟩ := data j h₁ h₂
  exact oneStep _ _ _ _ _ _ _ _ _ hb hk gap ha (bound h)

/-- Cross-multiplied ratio growth gives doubling after flooring. -/
theorem floor_double (L n n' b b' : Nat) (hL : 4 ≤ L) (hb : 0 < b) (hb' : 0 < b')
    (ratio : L*n*b' ≤ 2*n'*b) : 2*(n/b) ≤ n'/b' := by
  apply (Nat.le_div_iff_mul_le hb').mpr
  apply Nat.le_of_mul_le_mul_right _ hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:Nat) by decide)
  calc
    _ = 4 * ((n/b) * b) * b' := by rw [show 4 = 2*2 by decide]; ac_rfl
    _ ≤ L*n*b' := Nat.mul_le_mul_right _ (Nat.mul_le_mul hL (Nat.div_mul_le_self _ _))
    _ ≤ _ := by rw [← Nat.mul_assoc 2 n' b]; exact ratio

theorem gapFromStart (m : Nat → Nat) (g s d : Nat) (start : g ≤ m s)
    (doubles : ∀ j, s ≤ j → j < s+d → 2 * m j ≤ m (j+1)) :
    ∀ j, s ≤ j → j < s+d → m j + g ≤ m (j+1) := by
  have reach : ∀ i ≤ d, g ≤ m (s+i) := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have step := doubles (s+i) (by omega) (by omega)
      rw [← Nat.add_assoc]; omega
  intro j hj ht
  have hp := reach (j-s) (by omega)
  rw [Nat.add_sub_of_le hj] at hp
  have step := doubles j hj ht
  omega

/-- The zero-terminal case at m_j = floor(n_j/b_j), L ≥ 4. -/
theorem fromRatios (L B K g A s d : Nat) (n b e α : Nat → Nat)
    (hL : 4 ≤ L) (hb : 2 ≤ B) (hk : 2*K ≤ loss B g)
    (start : g ≤ n s / b s) (terminal : e (s+d) = 0)
    (data : ∀ j, s ≤ j → j < s+d →
      0 < b j ∧ 0 < b (j+1) ∧ L*n j*b (j+1) ≤ 2*n (j+1)*b j ∧ α j ≤ A ∧
      (loss B (n (j+1) / b (j+1)) * e (j+1) ≤ 2*A →
       loss B (n j / b j) * e j ≤ loss B (n j / b j) * (K * e (j+1)) + α j)) :
    loss B (n s / b s) * e s ≤ 2*A ∧
    2^d * (loss B (n s / b s) * e s) + 2*A ≤ 2^d * (2*A) := by
  let m := fun j => n j / b j
  have gap := gapFromStart m g s d start (by
    intro j h ht
    obtain ⟨hp, hp', hratio, _⟩ := data j h ht
    exact floor_double _ _ _ _ _ hL hp hp' hratio)
  have end0 : load B m e (s+d) = 0 := by rw [load, terminal, Nat.mul_zero]
  have out := transfer B K g A s d m e α hb hk (by rw [end0]; exact Nat.zero_le _) (by
    intro j hj ht
    obtain ⟨_, _, _, ha, step⟩ := data j hj ht
    exact ⟨gap j hj ht, ha, step⟩)
  rw [end0, Nat.zero_add] at out
  exact out

end WindingTail
