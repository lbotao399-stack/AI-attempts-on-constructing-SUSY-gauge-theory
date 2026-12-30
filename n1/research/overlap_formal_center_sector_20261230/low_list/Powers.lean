import Clip

/-! Exact natural-number version of the coefficient comparison.
Use exponent m = 2q. The first component of each row is the threshold.
The second component is the singular value, with one row per skew pair. -/
namespace LowList

def dropProd (xs : List Row) (r : Nat) : Nat :=
  product Prod.snd (xs.drop r)

/-- Coefficients of the product of (sigma^m + X), indexed by powers of X. -/
def coeff (m : Nat) : List Row → Nat → Nat
  | [], 0 => 1
  | [], _+1 => 0
  | a::xs, 0 => a.2 ^ m * coeff m xs 0
  | a::xs, r+1 => a.2 ^ m * coeff m xs (r+1) + coeff m xs r

theorem coeff_zero (m : Nat) (xs : List Row) :
    coeff m xs 0 = (dropProd xs 0)^m := by
  induction xs with
  | nil => simp [coeff, dropProd, product]
  | cons a xs ih =>
    rw [coeff, ih]
    simp [dropProd, product, Nat.mul_pow]

theorem coeff_over (m : Nat) (xs : List Row) (r : Nat) (h : xs.length < r) :
    coeff m xs r = 0 := by
  induction xs generalizing r with
  | nil =>
    cases r with
    | zero => omega
    | succ r => rfl
  | cons a xs ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [List.length_cons] at h
      rw [coeff, ih (r+1) (by omega), ih r (by omega)]
      simp

theorem coeff_lower (m : Nat) (xs : List Row) (r : Nat) (h : r ≤ xs.length) :
    (dropProd xs r)^m ≤ coeff m xs r := by
  induction xs generalizing r with
  | nil => rw [Nat.eq_zero_of_le_zero h, coeff_zero]; exact Nat.le_refl _
  | cons a xs ih =>
    cases r with
    | zero => rw [coeff_zero]; exact Nat.le_refl _
    | succ r =>
      rw [coeff]
      exact Nat.le_trans (ih r (Nat.le_of_succ_le_succ h)) (Nat.le_add_left _ _)

theorem drop_step (a : Row) (xs : List Row) (r : Nat) (hr : r < xs.length)
    (ha : ∀ b ∈ xs, a.2 ≤ b.2) :
    a.2 * dropProd xs (r+1) ≤ dropProd xs r := by
  induction xs generalizing r with
  | nil => simp at hr
  | cons b xs ih =>
    cases r with
    | zero => exact Nat.mul_le_mul_right _ (ha b (by simp))
    | succ r => exact ih r (Nat.lt_of_succ_lt_succ hr) (fun c hc => ha c (by simp [hc]))

theorem coeff_upper (m : Nat) (xs : List Row) (r : Nat) (hs : Sorted xs) :
    coeff m xs r ≤ xs.length^r * (dropProd xs r)^m := by
  induction xs generalizing r with
  | nil =>
    cases r with
    | zero => simp [coeff_zero]
    | succ r => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    cases r with
    | zero => simp [coeff_zero]
    | succ r =>
      have h1 : a.2^m * coeff m xs (r+1) ≤ xs.length^(r+1) * (dropProd xs r)^m := by
        by_cases hr : r < xs.length
        · calc
            _ ≤ a.2^m * (xs.length^(r+1) * (dropProd xs (r+1))^m) :=
              Nat.mul_le_mul_left _ (ih _ ht)
            _ = xs.length^(r+1) * (a.2 * dropProd xs (r+1))^m := by
              rw [Nat.mul_pow]; ac_rfl
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
              (drop_step a xs r hr (fun b hb => (ha b hb).2)) _)
        · rw [coeff_over _ _ _ (by omega), Nat.mul_zero]; exact Nat.zero_le _
      rw [coeff]
      apply Nat.le_trans (Nat.add_le_add h1 (ih r ht))
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      rw [Nat.pow_succ, List.length_cons, Nat.pow_succ]
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

def massTerm (m : Nat) (xs : List Row) (r : Nat) : Nat :=
  (product Prod.fst (xs.take r))^m * coeff m xs r

def massPower (m : Nat) (xs : List Row) : Nat :=
  sumTo (massTerm m xs) xs.length

theorem massTerm_lower (m : Nat) (xs : List Row) (r : Nat) (hr : r ≤ xs.length) :
    (split xs r)^m ≤ massTerm m xs r := by
  rw [split, Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (coeff_lower m xs r hr)

theorem massTerm_upper (m : Nat) (xs : List Row) (r : Nat) (hr : r ≤ xs.length)
    (hs : Sorted xs) (h : xs.length ≤ 2^m) :
    massTerm m xs r ≤ (clip (scale 2 1 xs))^m := by
  have hscale : split (scale 2 1 xs) r = 2^r * split xs r := by
    rw [scale_split _ _ _ _ hr]; simp [weight]
  calc
    _ ≤ (product Prod.fst (xs.take r))^m * ((2^m)^r * (dropProd xs r)^m) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (coeff_upper _ _ _ hs)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)))
    _ = (split (scale 2 1 xs) r)^m := by
      rw [hscale, Nat.mul_pow, split, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm m r, Nat.pow_mul]
      unfold dropProd
      ac_rfl
    _ ≤ _ := Nat.pow_le_pow_left (split_le _ _) _

theorem sumTo_const (c n : Nat) : sumTo (fun _ => c) n = (n+1) * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, Nat.succ_mul (n+1)]

/-- Denominator-free coefficient criterion retaining every zero and tie. -/
theorem mass_squeeze (m : Nat) (xs : List Row) (hs : Sorted xs)
    (h : xs.length ≤ 2^m) :
    (clip xs)^m ≤ massPower m xs ∧
    massPower m xs ≤ (xs.length+1) * (clip (scale 2 1 xs))^m := by
  constructor
  · obtain ⟨r, hr, e⟩ := (clip_is_max xs hs).2
    rw [← e]
    exact Nat.le_trans (massTerm_lower m xs r hr) (term_le_sumTo _ _ _ hr)
  · rw [← sumTo_const]
    exact sumTo_mono _ (fun r hr => massTerm_upper _ _ r hr hs h)

end LowList
