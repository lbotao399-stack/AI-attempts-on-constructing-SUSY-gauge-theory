import Mathlib

/-! # Checked enclosures for the finite reflection calculation

Endpoints are naturals in units of 2⁻²⁵⁶. Each operation propagates
its domain conditions. The final sign test requires every check to
succeed. All numerical comparisons reduce inside Lean's kernel. -/

namespace Paper.ReflectionTest

def scale : ℕ := 2 ^ 256

structure Box where
  lo : ℕ
  hi : ℕ
  ok : Bool

namespace Box

def whole (n : ℕ) : Box := ⟨n*scale,n*scale,true⟩

instance : Add Box where
  add a b := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩

instance : Sub Box where
  sub a b := ⟨a.lo-b.hi,a.hi-b.lo,a.ok && b.ok && decide (b.hi ≤ a.lo)⟩

instance : Mul Box where
  mul a b := ⟨a.lo*b.lo/scale,a.hi*b.hi/scale+1,a.ok && b.ok⟩

instance : Div Box where
  div a b := ⟨a.lo*scale/b.hi,a.hi*scale/b.lo+1,a.ok && b.ok && decide (0 < b.lo)⟩

/-- The iteration only proposes bounds. Both are checked by squaring. -/
private def newton (n : ℕ) : ℕ → ℕ
  | 0 => 8 * scale
  | k+1 => let v := newton n k; (v+n/v)/2

def root (a : Box) : Box :=
  let l := newton (a.lo*scale) 16 - 1
  let u := newton (a.hi*scale) 16 + 1
  ⟨l,u,a.ok && decide (l*l ≤ a.lo*scale) && decide (a.hi*scale ≤ u*u)⟩

def Holds (a : Box) (x : ℝ) : Prop :=
  a.ok = true → (a.lo:ℝ) ≤ x*scale ∧ x*scale ≤ a.hi

lemma spos : 0 < scale := by unfold scale; positivity
lemma rpos : (0:ℝ) < scale := by exact_mod_cast spos

variable {a b : Box} {x y : ℝ}

theorem exact_whole (n : ℕ) : (whole n).Holds n := by
  simp [whole,Holds]

lemma Holds.nonneg (h : a.Holds x) (ha : a.ok) : 0 ≤ x := by
  apply nonneg_of_mul_nonneg_left _ rpos
  exact (Nat.cast_nonneg _).trans (h ha).1

theorem Holds.add (h : a.Holds x) (k : b.Holds y) : (a+b).Holds (x+y) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  change ((a.lo+b.lo:ℕ):ℝ) ≤ _ ∧ _ ≤ ((a.hi+b.hi:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_add,add_mul]
  exact ⟨add_le_add (h u).1 (k v).1,add_le_add (h u).2 (k v).2⟩

theorem Holds.sub (h : a.Holds x) (k : b.Holds y) : (a-b).Holds (x-y) := by
  intro ok
  change (a.ok && b.ok && decide (b.hi ≤ a.lo)) = true at ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨u,v⟩,e⟩ := ok
  have f : b.lo ≤ a.hi := by
    have t : (b.lo:ℝ) ≤ a.hi :=
      (k v).1.trans ((k v).2.trans ((Nat.cast_le.mpr e).trans ((h u).1.trans (h u).2)))
    exact_mod_cast t
  change ((a.lo-b.hi:ℕ):ℝ) ≤ _ ∧ _ ≤ ((a.hi-b.lo:ℕ):ℝ)
  rw [Nat.cast_sub e,Nat.cast_sub f,sub_mul]
  exact ⟨sub_le_sub (h u).1 (k v).2,sub_le_sub (h u).2 (k v).1⟩

private lemma floor_bounds (n d : ℕ) (hd : 0 < d) :
    ((n/d:ℕ):ℝ)*d ≤ n ∧ (n:ℝ) ≤ ((n/d+1:ℕ):ℝ)*d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · exact_mod_cast (Nat.lt_mul_div_succ n hd).le.trans_eq (mul_comm _ _)

theorem Holds.mul (h : a.Holds x) (k : b.Holds y) : (a*b).Holds (x*y) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from ok)
  change ((a.lo*b.lo/scale:ℕ):ℝ) ≤ _ ∧ _ ≤ ((a.hi*b.hi/scale+1:ℕ):ℝ)
  have e : x*y*scale*(scale:ℝ) = (x*scale)*(y*scale) := by ring
  constructor
  · apply le_of_mul_le_mul_right _ rpos
    apply (floor_bounds (a.lo*b.lo) _ spos).1.trans
    rw [Nat.cast_mul,e]
    exact mul_le_mul (h u).1 (k v).1 (by positivity) ((Nat.cast_nonneg _).trans (h u).1)
  · apply le_of_mul_le_mul_right _ rpos
    apply le_trans _ (floor_bounds (a.hi*b.hi) _ spos).2
    rw [Nat.cast_mul,e]
    exact mul_le_mul (h u).2 (k v).2 ((Nat.cast_nonneg _).trans (k v).1) (by positivity)

theorem Holds.div (h : a.Holds x) (k : b.Holds y) : (a/b).Holds (x/y) := by
  intro ok
  change (a.ok && b.ok && decide (0 < b.lo)) = true at ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨u,v⟩,e⟩ := ok
  have yl : 0 < y*scale := lt_of_lt_of_le (by exact_mod_cast e) (k v).1
  have yp := pos_of_mul_pos_left yl rpos.le
  have t : x/y*scale*(y*scale) = (x*scale)*scale := by field_simp
  have f : 0 < b.hi := by exact_mod_cast yl.trans_le (k v).2
  change ((a.lo*scale/b.hi:ℕ):ℝ) ≤ _ ∧ _ ≤ ((a.hi*scale/b.lo+1:ℕ):ℝ)
  constructor
  · apply le_of_mul_le_mul_right _ yl
    rw [t]
    apply (mul_le_mul_of_nonneg_left (k v).2 (Nat.cast_nonneg _)).trans
    apply (floor_bounds (a.lo*scale) _ f).1.trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h u).1 rpos.le
  · apply le_of_mul_le_mul_right _ yl
    rw [t]
    apply le_trans _ (mul_le_mul_of_nonneg_left (k v).1 (Nat.cast_nonneg _))
    apply le_trans _ (floor_bounds (a.hi*scale) _ e).2
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h u).2 rpos.le

theorem Holds.root (h : a.Holds x) : a.root.Holds (Real.sqrt x) := by
  intro ok
  change (a.ok && decide (a.root.lo*a.root.lo ≤ a.lo*scale) &&
      decide (a.hi*scale ≤ a.root.hi*a.root.hi)) = true at ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨u,v⟩,w⟩ := ok
  have e : Real.sqrt x * scale = Real.sqrt (x*scale*scale) := by
    rw [mul_assoc,← sq,Real.sqrt_mul (h.nonneg u),Real.sqrt_sq rpos.le]
  rw [e]
  constructor
  · apply Real.le_sqrt_of_sq_le
    apply le_trans _ (mul_le_mul_of_nonneg_right (h u).1 rpos.le)
    rw [sq]
    exact_mod_cast v
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right (h u).2 rpos.le).trans ?_⟩
    rw [sq]
    exact_mod_cast w

end Box
end Paper.ReflectionTest
