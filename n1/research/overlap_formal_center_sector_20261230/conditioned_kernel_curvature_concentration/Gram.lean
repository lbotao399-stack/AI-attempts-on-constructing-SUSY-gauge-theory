import Std

namespace ResponseCost

/-- Diagonal weights of a spatial cut times a clipped Gram spectrum.
All factors use integer units. -/
def score (cap scale : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p,g)::xs => p*min cap (scale*g) + score cap scale xs

def mass : List (Nat × Nat) → Nat
  | [] => 0
  | (p,_)::xs => p + mass xs

theorem split (a b : List (Nat × Nat)) (C S : Nat) :
    score C S (a ++ b) = score C S a + score C S b := by
  induction a with
  | nil => simp [score]
  | cons x xs ih =>
    cases x
    simp only [List.cons_append, score, ih, Nat.add_assoc]

theorem headCost (a : List (Nat × Nat)) (C S D : Nat) (h : ∀ x ∈ a, x.1 ≤ D) :
    score C S a ≤ a.length*(D*C) := by
  induction a with
  | nil => simp [score]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases x with ⟨p,g⟩
    rw [score,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*_)]
    exact Nat.add_le_add (Nat.mul_le_mul hx (Nat.min_le_left _ _)) hi

theorem tailCost (a : List (Nat × Nat)) (C S L : Nat) (h : ∀ x ∈ a, x.2 ≤ L) :
    score C S a ≤ mass a*(S*L) := by
  induction a with
  | nil => simp [score, mass]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases x with ⟨p,g⟩
    rw [score,mass,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left p (Nat.le_trans (Nat.min_le_right _ _)
       (Nat.mul_le_mul_left S hx))) hi

theorem active (a b : List (Nat × Nat)) (C S D L k R : Nat)
    (ha : ∀ x ∈ a, x.1 ≤ D) (hb : ∀ x ∈ b, x.2 ≤ L)
    (hk : a.length ≤ k) (hr : mass b ≤ R) :
    score C S (a ++ b) ≤ k*(D*C) + R*(S*L) := by
  rw [split]
  exact Nat.add_le_add (Nat.le_trans (headCost a C S D ha) (Nat.mul_le_mul_right _ hk))
    (Nat.le_trans (tailCost b C S L hb) (Nat.mul_le_mul_right _ hr))

/-- AC endpoint and vector allocation under an arbitrary list of roots. -/
def marked (w f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => marked w f n + w n*f n

theorem weighted (n : Nat) (w f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) : marked w f n ≤ marked w g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [marked, marked]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega)))
      (Nat.mul_le_mul_left _ (h n (by omega)))

theorem markedCost (n : Nat) (w f : Nat → Nat) (B : Nat)
    (h : ∀ i, i < n → f i ≤ B) :
    marked w f n ≤ marked w (fun _ => 1) n * B := by
  induction n with
  | zero => simp [marked]
  | succ n ih =>
    rw [marked, marked, Nat.add_mul, Nat.mul_one]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega)))
      (Nat.mul_le_mul_left _ (h n (by omega)))

theorem fourier (M s v : Nat) (hs : 0 < s) (h : s*s ≤ M * (s*v)) :
    1 ≤ M*v := by
  rw [Nat.mul_left_comm] at h
  exact Nat.le_trans hs (Nat.le_of_mul_le_mul_left h hs)

end ResponseCost
