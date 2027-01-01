import IndexFour.Section

namespace IndexFour
noncomputable section

namespace Count

/-- If each bad event determines one coordinate from the others, fewer events than values cannot cover all assignments. -/
theorem avoid {X Y V : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype V]
    (bad : Y → (X → V) → Prop) (small : Fintype.card Y < Fintype.card V)
    (unique : ∀ y, ∃ x, ∀ s t, bad y s → bad y t → (∀ z, z ≠ x → s z = t z) → s = t) :
    ∃ s, ∀ y, ¬ bad y s := by
  classical
  by_contra! cover
  choose event hevent using cover
  choose site hsite using unique
  -- Record a bad event and replace the recoverable coordinate by an arbitrary extra value.
  let encode : (X → V) × V → (X → V) × Y := fun ⟨s, v⟩ =>
    (Function.update s (site (event s)) v, event s)
  have inj : Function.Injective encode := by
    rintro ⟨s, v⟩ ⟨t, w⟩ h
    obtain ⟨e, hy⟩ := Prod.mk.inj h
    change event s = event t at hy
    change Function.update s (site (event s)) v = Function.update t (site (event t)) w at e
    rw [hy] at e
    refine Prod.ext (hsite (event t) s t (hy ▸ hevent s) (hevent t) ?_) ?_
    · intro z hz
      simpa only [Function.update_of_ne hz] using congrFun e z
    · simpa only [Function.update_self] using congrFun e (site (event t))
  have le := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod, Fintype.card_prod] at le
  have pos : 0 < Fintype.card (X → V) := by
    rw [Fintype.card_fun]
    exact pow_pos (lt_of_le_of_lt (Nat.zero_le _) small) _
  exact not_lt_of_ge le (Nat.mul_lt_mul_of_pos_left small pos)

/-- Two coordinates for each complex entry. -/
abbrev Data (K : ℕ) := (Fin 2 × Fin 2 × Bool) → Fin K

variable {K : ℕ}

def digit (a : Fin K) : ℝ := (a.val : ℝ) / (3 * K)

def grid (s : Data K) : Pair := Matrix.of fun i j => ⟨digit (s (i,j,false)), digit (s (i,j,true))⟩

/-- The eight real coordinates each contribute at most 1/9 to the squared length. -/
theorem grid_le (hk : 0 < K) (s : Data K) : len (grid s) ≤ 1 := by
  have coord (a : Fin K) : digit a * digit a ≤ 1 / 9 := by
    have lo : 0 ≤ digit a := by unfold digit; positivity
    have hi : digit a ≤ 1 / 3 := by
      rw [digit, div_le_iff₀ (by positivity)]
      linarith [show (a.val : ℝ) ≤ K by exact_mod_cast a.isLt.le]
    nlinarith
  have entry (i j : Fin 2) : ‖grid s i j‖ ^ 2 ≤ 2 / 9 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact (add_le_add (coord (s (i,j,false))) (coord (s (i,j,true)))).trans (by norm_num)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  calc
    sq (grid s) ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (2 / 9 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry i j
    _ ≤ 1 ^ 2 := by norm_num

theorem digit_eq (hk : 0 < K) {a b : Fin K} (h : |digit a - digit b| < 1 / (3 * K)) : a = b := by
  have pos : 0 < (3 : ℝ) * K := by positivity
  rw [digit, digit, ← sub_div, abs_div, abs_of_pos pos, div_lt_div_iff_of_pos_right pos, abs_lt] at h
  have ab : a.val < b.val + 1 := by exact_mod_cast (show (a.val : ℝ) < b.val + 1 by linarith)
  have ba : b.val < a.val + 1 := by exact_mod_cast (show (b.val : ℝ) < a.val + 1 by linarith)
  omega

/-- A strict distance bound of one grid step forces equality in every coordinate. -/
theorem grid_eq (hk : 0 < K) {s t : Data K} (h : len (grid s - grid t) < 1 / (3 * K)) : s = t := by
  rw [len_flat] at h
  funext ⟨i, j, b⟩
  have e : ‖grid s i j - grid t i j‖ < 1 / (3 * K) :=
    (PiLp.norm_apply_le (flat (grid s - grid t)) (i,j)).trans_lt h
  cases b
  · exact digit_eq hk ((Complex.abs_re_le_norm _).trans_lt e)
  · exact digit_eq hk ((Complex.abs_im_le_norm _).trans_lt e)

/-- Two short sums that agree away from the distinguished site must use the same grid value there. -/
theorem unique_bad {X : Type} [Fintype X] [DecidableEq X] (hk : 0 < K)
    (q : X → Pair) (x : X) (bound : ∀ v, len v ≤ 17 * len (q x * v))
    (s t : X → Data K)
    (hs : len (∑ z, q z * grid (s z)) < 1 / (102 * K))
    (ht : len (∑ z, q z * grid (t z)) < 1 / (102 * K))
    (agree : ∀ z, z ≠ x → s z = t z) : s = t := by
  funext z
  by_cases hz : z = x
  · subst z
    apply grid_eq hk
    have diff : (∑ z, q z * grid (s z)) - (∑ z, q z * grid (t z)) = q x * (grid (s x) - grid (t x)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x, mul_sub]
      · intro z _ h
        rw [agree z h, sub_self]
      · simp
    calc
      len (grid (s x) - grid (t x)) ≤ 17 * len (q x * (grid (s x) - grid (t x))) := bound _
      _ < 17 * (1 / (102 * K) + 1 / (102 * K)) := by
        rw [← diff, len_flat, flat_sub]
        rw [len_flat] at hs ht
        exact mul_lt_mul_of_pos_left ((norm_sub_le _ _).trans_lt (add_lt_add hs ht)) (by norm_num)
      _ = 1 / (3 * K) := by ring
  · exact agree z hz

end Count

open Count

/-- Choose bounded pairs so that every weighted sum meets the required lower bound. -/
theorem count : Count := by
  intro X Y _ _ _ q K hq small
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro h; simp [h] at small)
  let bad (y : Y) (s : X → Data K) := len (∑ z, q y z * grid (s z)) < 1 / (102 * K)
  have card : Fintype.card Y < Fintype.card (Data K) := by
    simpa [Data, Fintype.card_fun, Fintype.card_prod] using small
  obtain ⟨s, hs⟩ := avoid bad card fun y => by
    obtain ⟨x, hx⟩ := hq y
    exact ⟨x, unique_bad hk (q y) x hx⟩
  exact ⟨fun x => grid (s x), fun x => grid_le hk _, fun y => le_of_not_gt (hs y)⟩

end
end IndexFour

example : IndexFour.Count := IndexFour.count
#print axioms IndexFour.count
