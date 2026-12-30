import Std

/- Integer squared heights in common units. The truncation keeps
   signed orders strictly below k. -/
namespace CutDefect

def loss (t y a : Int) := max t a - max y a

def weight (y : Int) : List Int → Int
  | [] => 1
  | a::xs => max y a * weight y xs

def bill (t y R : Int) : List Int → Int
  | [] => 1
  | a::xs => (max t a + R * loss t y a) * bill t y R xs

def cut (t y : Int) : List Int → Nat → Int
  | _, 0 => 0
  | [], _+1 => 1
  | a::xs, j+1 => max t a * cut t y xs (j+1) - loss t y a * cut t y xs j

theorem split (t y a u v w : Int) :
    max t a * u - loss t y a * v - max y a * w =
      max t a * (u-w) - loss t y a * (v-w) := by
  rw [Int.mul_sub,Int.mul_sub]
  have h : loss t y a * w = max t a * w - max y a * w := Int.sub_mul _ _ _
  omega

theorem allOrders (t y : Int) (xs : List Int) (k : Nat) (h : xs.length < k) :
    cut t y xs k = weight y xs := by
  induction xs generalizing k with
  | nil =>
    cases k
    · omega
    · rfl
  | cons a xs ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [List.length_cons] at h
      rw [cut,weight,ih _ (by omega),ih _ (by omega)]
      unfold loss
      rw [Int.sub_mul]
      omega

theorem budget (t y R : Int) (ht : y ≤ t) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (xs : List Int) : 0 ≤ weight y xs ∧ weight y xs ≤ bill t y R xs := by
  induction xs with
  | nil => simp [bill,weight]
  | cons a xs ih =>
    rw [weight,bill]
    have ha : 0 ≤ max y a := by omega
    have hb : 0 ≤ loss t y a := by unfold loss; omega
    have hc := Int.mul_nonneg hr hb
    have hd : max y a ≤ max t a + R * loss t y a := by omega
    exact ⟨Int.mul_nonneg ha ih.1, Int.le_trans (Int.mul_le_mul_of_nonneg_left ih.2 ha)
      (Int.mul_le_mul_of_nonneg_right hd (Int.le_trans ih.1 ih.2))⟩

def err (t y R : Int) (xs : List Int) (k : Nat) :=
  R^k * (cut t y xs k - weight y xs)

theorem step (t y R a : Int) (xs : List Int) (j : Nat) :
    err t y R (a::xs) (j+1) =
      max t a * err t y R xs (j+1) - R * loss t y a * err t y R xs j := by
  unfold err
  rw [cut,weight,split,Int.mul_sub,Int.pow_succ]
  congr 1 <;> ac_rfl

theorem hull (a b u v m : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : -m ≤ u ∧ u ≤ m) (hv : -m ≤ v ∧ v ≤ m) :
    -((a+b)*m) ≤ a*u-b*v ∧ a*u-b*v ≤ (a+b)*m := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hu.1 ha
  have h₂ := Int.mul_le_mul_of_nonneg_left hu.2 ha
  have h₃ := Int.mul_le_mul_of_nonneg_left hv.1 hb
  have h₄ := Int.mul_le_mul_of_nonneg_left hv.2 hb
  rw [Int.mul_neg] at h₁ h₃
  rw [Int.add_mul]
  omega

theorem truncation (t y R : Int) (ht : y ≤ t) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (xs : List Int) (k : Nat) :
    -(bill t y R xs) ≤ err t y R xs k ∧ err t y R xs k ≤ bill t y R xs := by
  induction xs generalizing k with
  | nil =>
    cases k <;> simp [err,cut,weight,bill]
  | cons a xs ih =>
    cases k with
    | zero =>
      have h := budget t y R ht hy hr (a::xs)
      simp only [err,Int.pow_zero,Int.one_mul,cut]
      omega
    | succ j =>
      rw [step,bill]
      have hd : 0 ≤ loss t y a := by unfold loss; omega
      exact hull _ _ _ _ _ (by omega) (Int.mul_nonneg hr hd) (ih (j+1)) (ih j)

/- Finite mixtures are kept unnormalized. Weights may include
   hard determinants and zeros. -/
def mix (μ : List (Int × List Int)) (f : List Int → Int) :=
  (μ.map (fun p => p.1*f p.2)).sum

theorem tilted (t y R : Int) (ht : y ≤ t) (hy : 0 ≤ y) (hr : 0 ≤ R)
    (μ : List (Int × List Int)) (hm : ∀ p ∈ μ, 0 ≤ p.1) (k : Nat) :
    let e := mix μ (fun xs => err t y R xs k);
    let b := mix μ (bill t y R);
    -b ≤ e ∧ e ≤ b := by
  induction μ with
  | nil => simp [mix]
  | cons p μ ih =>
    obtain ⟨w,xs⟩ := p
    have hw : 0 ≤ w := hm (w,xs) (by simp)
    have h := ih (fun q hq => hm q (List.mem_cons_of_mem _ hq))
    have b := truncation t y R ht hy hr xs k
    have u := Int.mul_le_mul_of_nonneg_left b.1 hw
    have v := Int.mul_le_mul_of_nonneg_left b.2 hw
    rw [Int.mul_neg] at u
    simp only [mix,List.map_cons,List.sum_cons] at h ⊢
    omega

end CutDefect
