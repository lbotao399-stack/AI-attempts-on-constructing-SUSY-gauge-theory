import Std

/-! Integer-scaled nonnegative data. Row order is (threshold, singular value).
No division, no nonzero singular-value assumption. -/
namespace LowList

abbrev Row := Nat × Nat

def product (f : Row → Nat) : List Row → Nat
  | [] => 1
  | a :: xs => f a * product f xs

def clip (xs : List Row) : Nat := product (fun a => max a.1 a.2) xs

def split (xs : List Row) (k : Nat) : Nat :=
  product Prod.fst (xs.take k) * product Prod.snd (xs.drop k)

def Sorted (xs : List Row) : Prop :=
  xs.Pairwise fun a b => b.1 ≤ a.1 ∧ a.2 ≤ b.2

/-- After the first strict preference for σ, no later row strictly prefers τ. -/
def Crossing (xs : List Row) : Prop :=
  xs.Pairwise fun a b => a.1 < a.2 → b.1 ≤ b.2

theorem sorted_crossing {xs : List Row} (h : Sorted xs) : Crossing xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
    intro b hb hab
    obtain ⟨h₁, h₂⟩ := ha b hb
    exact Nat.le_trans h₁ (Nat.le_trans (Nat.le_of_lt hab) h₂)

theorem split_zero (xs : List Row) : split xs 0 = product Prod.snd xs := by
  simp [split, product]

theorem split_succ (a : Row) (xs : List Row) (k : Nat) :
    split (a :: xs) (k+1) = a.1 * split xs k := by
  simp only [split, List.take_succ_cons, List.drop_succ_cons, product, Nat.mul_assoc]

theorem sigma_le_clip (xs : List Row) : product Prod.snd xs ≤ clip xs := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons a xs ih => exact Nat.mul_le_mul (Nat.le_max_right a.1 a.2) ih

theorem sigma_eq_clip (xs : List Row) (h : ∀ a ∈ xs, a.1 ≤ a.2) :
    product Prod.snd xs = clip xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.2 * product Prod.snd xs = max a.1 a.2 * clip xs
    rw [Nat.max_eq_right (h a (by simp)), ih (fun b hb => h b (by simp [hb]))]

theorem clip_pos (xs : List Row) (h : ∀ a ∈ xs, 0 < a.1) : 0 < clip xs := by
  induction xs with
  | nil => exact Nat.zero_lt_succ 0
  | cons a xs ih =>
    exact Nat.mul_pos (Nat.lt_of_lt_of_le (h a (by simp)) (Nat.le_max_left a.1 a.2))
      (ih (fun b hb => h b (by simp [hb])))

/-- Every split is bounded, even without ordering the rows. -/
theorem split_le (xs : List Row) (k : Nat) : split xs k ≤ clip xs := by
  induction xs generalizing k with
  | nil => simp [split, clip, product]
  | cons a xs ih =>
    cases k with
    | zero => rw [split_zero]; exact sigma_le_clip _
    | succ k =>
      rw [split_succ]
      exact Nat.mul_le_mul (Nat.le_max_left a.1 a.2) (ih k)

/-- A maximizing cut, with ties taken on the threshold side until a strict crossing. -/
def cut : List Row → Nat
  | [] => 0
  | a :: xs => if a.2 ≤ a.1 then cut xs + 1 else 0

theorem cut_le (xs : List Row) : cut xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [cut, List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

theorem cut_eq (xs : List Row) (h : Crossing xs) : split xs (cut xs) = clip xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    by_cases e : a.2 ≤ a.1
    · rw [cut, if_pos e, split_succ, ih ht]
      change a.1 * clip xs = max a.1 a.2 * clip xs
      rw [Nat.max_eq_left e]
    · rw [cut, if_neg e, split_zero]
      apply sigma_eq_clip
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_of_not_ge e
      · exact ha b hb (Nat.lt_of_not_ge e)

theorem clip_is_max (xs : List Row) (h : Sorted xs) :
    (∀ k ≤ xs.length, split xs k ≤ clip xs) ∧
    ∃ k ≤ xs.length, split xs k = clip xs :=
  ⟨fun k _ => split_le xs k, cut xs, cut_le xs, cut_eq xs (sorted_crossing h)⟩

/-- A sum over all n+1 cuts including both endpoints. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

theorem sumTo_mono {f g : Nat → Nat} (n : Nat) (h : ∀ k ≤ n, f k ≤ g k) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    exact Nat.add_le_add (ih (fun k hk => h k (Nat.le.step hk))) (h _ (Nat.le_refl _))

theorem term_le_sumTo (f : Nat → Nat) (n k : Nat) (h : k ≤ n) : f k ≤ sumTo f n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | succ n ih =>
    rw [sumTo]
    by_cases e : k = n + 1
    · rw [e]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem sumTo_mul (f : Nat → Nat) (n c : Nat) :
    sumTo (fun k => f k * c) n = sumTo f n * c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, Nat.add_mul]

def weight (p q n k : Nat) : Nat := p ^ k * q ^ (n - k)

def geom (p q n : Nat) : Nat := sumTo (weight p q n) n

def weighted (p q : Nat) (xs : List Row) : Nat :=
  sumTo (fun k => weight p q xs.length k * split xs k) xs.length

theorem geom_succ (p q n : Nat) :
    geom p q (n+1) = geom p q n * q + p ^ (n+1) := by
  have eq : ∀ j ≤ n, sumTo (weight p q (n+1)) j = sumTo (weight p q n) j * q := by
    intro j
    induction j with
    | zero => intro _; simp [sumTo, weight, Nat.pow_succ]
    | succ j ih =>
      intro hj
      have e : n+1-(j+1) = n-(j+1)+1 := by omega
      rw [sumTo, sumTo, ih (by omega), Nat.add_mul]
      simp only [weight, e, Nat.pow_succ q, Nat.mul_assoc]
  unfold geom
  rw [sumTo, eq n (Nat.le_refl _)]
  simp [weight]

theorem geometric (p q n : Nat) (h : p ≤ q) :
    (q-p) * geom p q n + p ^ (n+1) = q ^ (n+1) := by
  induction n with
  | zero => simp [geom, sumTo, weight, Nat.sub_add_cancel h]
  | succ n ih =>
    rw [geom_succ, Nat.mul_add, Nat.pow_succ p (n+1)]
    calc
      _ = (q-p) * geom p q n * q + p ^ (n+1) * ((q-p)+p) := by
        rw [Nat.mul_add]; ac_rfl
      _ = _ := by
        rw [Nat.sub_add_cancel h, ← Nat.add_mul, ih, ← Nat.pow_succ]

theorem upper (p q : Nat) (xs : List Row) : weighted p q xs ≤ geom p q xs.length * clip xs := by
  unfold weighted geom
  rw [← sumTo_mul]
  exact sumTo_mono _ (fun k _ => Nat.mul_le_mul_left _ (split_le xs k))

theorem lower (p q : Nat) (xs : List Row) (h : Sorted xs) (hpq : p ≤ q) :
    p ^ xs.length * clip xs ≤ weighted p q xs := by
  obtain ⟨k, hk, he⟩ := (clip_is_max xs h).2
  have hw : p ^ xs.length ≤ weight p q xs.length k := by
    calc
      _ = p ^ k * p ^ (xs.length - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq _)
  unfold weighted
  rw [← he]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hw) (term_le_sumTo (fun j => weight p q xs.length j * split xs j) _ k hk)

theorem upper_sharp (p q : Nat) (xs : List Row) (h : p ≤ q) :
    (q-p) * weighted p q xs + p ^ (xs.length+1) * clip xs ≤ q ^ (xs.length+1) * clip xs := by
  calc
    _ ≤ (q-p) * (geom p q xs.length * clip xs) + p ^ (xs.length+1) * clip xs :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (upper p q xs)) _
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.add_mul, geometric p q _ h]

theorem squeeze (p q : Nat) (xs : List Row) (h : Sorted xs) (hpq : p < q) :
    p ^ xs.length * clip xs ≤ weighted p q xs ∧
    (q-p) * weighted p q xs ≤ q ^ (xs.length+1) * clip xs :=
  ⟨lower p q xs h (Nat.le_of_lt hpq),
    Nat.le_trans (Nat.le_add_right _ _) (upper_sharp p q xs (Nat.le_of_lt hpq))⟩


/-- Scaling numerator and denominator separately leaves the input order valid. -/
def scale (p q : Nat) (xs : List Row) : List Row :=
  xs.map fun a => (p * a.1, q * a.2)

theorem scale_sorted (p q : Nat) (xs : List Row) (h : Sorted xs) : Sorted (scale p q xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact ⟨Nat.mul_le_mul_left p (ha c hc).1, Nat.mul_le_mul_left q (ha c hc).2⟩

theorem scale_sigma (p q : Nat) (xs : List Row) :
    product Prod.snd (scale p q xs) = q ^ xs.length * product Prod.snd xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change q * a.2 * product Prod.snd (scale p q xs) = q ^ (xs.length+1) * (a.2 * product Prod.snd xs)
    rw [ih, Nat.pow_succ]; ac_rfl

theorem scale_split (p q : Nat) (xs : List Row) (k : Nat) (hk : k ≤ xs.length) :
    split (scale p q xs) k = weight p q xs.length k * split xs k := by
  induction k generalizing xs with
  | zero =>
    rw [split_zero, split_zero, scale_sigma]
    simp [weight]
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons a xs =>
      change split ((p * a.1, q * a.2) :: scale p q xs) (k+1) = _
      rw [split_succ, split_succ, ih xs (Nat.le_of_succ_le_succ hk)]
      simp only [weight, List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.pow_succ p]
      ac_rfl

theorem scaled_lower (p q : Nat) (xs : List Row) (h : Sorted xs) :
    clip (scale p q xs) ≤ weighted p q xs := by
  obtain ⟨k, hk, he⟩ := (clip_is_max _ (scale_sorted p q xs h)).2
  have hlen : k ≤ xs.length := by simpa [scale] using hk
  rw [← he, scale_split p q xs k hlen]
  exact term_le_sumTo (fun j => weight p q xs.length j * split xs j) _ k hlen

theorem common_scale (c : Nat) (xs : List Row) :
    clip (scale c c xs) = c ^ xs.length * clip xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change max (c*a.1) (c*a.2) * clip (scale c c xs) =
      c ^ (xs.length+1) * (max a.1 a.2 * clip xs)
    have e : max (c*a.1) (c*a.2) = c * max a.1 a.2 := by
      rcases Nat.le_total a.1 a.2 with ha | ha
      · rw [Nat.max_eq_right ha, Nat.max_eq_right (Nat.mul_le_mul_left c ha)]
      · rw [Nat.max_eq_left ha, Nat.max_eq_left (Nat.mul_le_mul_left c ha)]
    rw [e, ih, Nat.pow_succ]; ac_rfl

end LowList
