import Su2Construction.TorusMove

/-! Adapted from n1/research/lattice_moves_20261230/LatticeMove/Shift.lean
at 7b56eecdfacc9c327b71d1d26bb0ee3ee80b19ae (Hope7Happiness,
Claude Opus 5.6). Only the finite identities are needed. This file
does not import any reconstruction or mass-gap theorem. -/
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
namespace XuGap.Su2Construction.Torus

set_option maxHeartbeats 1500000

variable {n : ℕ} [NeZero n]

/-- The class of an integer. -/
def cls (n : ℕ) [NeZero n] (d : ℤ) : Fin n := ⟨(d % n).toNat, by
  have h := Int.emod_nonneg d (Int.natCast_ne_zero.2 (NeZero.ne n))
  have h' := Int.emod_lt_of_pos d (Int.natCast_pos.2 (NeZero.pos n))
  omega⟩

/-- How often `c + d` passes the seam. -/
def wraps (n : ℕ) (d : ℤ) (c : Fin n) : ℤ := (c.val + d) / n

theorem add_cls (d : ℤ) (c : Fin n) : ((c + cls n d).val : ℤ) = c.val + d - n * wraps n d c := by
  have h := Int.emod_nonneg d (Int.natCast_ne_zero.2 (NeZero.ne n))
  rw [Fin.val_add, Int.natCast_mod, Nat.cast_add]
  have : ((cls n d).val : ℤ) = d % n := by simp [cls, Int.toNat_of_nonneg h]
  rw [this, Int.add_emod_emod, Int.emod_def]; rfl

theorem wraps_unique {d : ℤ} {c : Fin n} {q r : ℤ} (h : (c.val : ℤ) + d = n * q + r) (h0 : 0 ≤ r) (h1 : r < n) :
    wraps n d c = q := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 (NeZero.pos n)
  unfold wraps
  exact ((Int.ediv_emod_unique hn).2 ⟨by linarith, h0, h1⟩).1

/-- One sign for each axis. -/
def turnSign (n : ℕ) (d : ℤ) (c : Fin n) : ℂ := if Even (wraps n d c) then 1 else -1

theorem turnSign_sq (d : ℤ) (c : Fin n) : turnSign n d c * turnSign n d c = 1 := by unfold turnSign; split <;> simp

theorem turnSign_star (d : ℤ) (c : Fin n) : star (turnSign n d c) = turnSign n d c := by unfold turnSign; split <;> simp

/-- The seam on one axis. -/
def axisSeam (c : Fin n) : ℂ := if c.val + 1 = n then -1 else 1

theorem axisSeam_add (d : ℤ) (c : Fin n) :
    axisSeam (c + cls n d) = turnSign n d c * turnSign n d (c + 1) * axisSeam c := by
  have hn : 0 < n := NeZero.pos n
  have e := add_cls d c
  have l := (c + cls n d).isLt
  set r := (c + cls n d).val
  set q := wraps n d c with hq
  have hc := c.isLt
  by_cases h1 : c.val + 1 = n
  · have v : ((c + 1 : Fin n).val : ℤ) = 0 := by
      rw [Fin.val_add]
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [Fin.val_one', Nat.mod_eq_of_lt h, h1, Nat.mod_self]; rfl
      · have := Nat.mod_lt (c.val + (1 : Fin n).val) hn
        omega
    by_cases h2 : r + 1 = n
    · have w : wraps n d (c + 1) = q := by
        refine wraps_unique (r := 0) ?_ le_rfl (by omega)
        have : (r : ℤ) = c.val := by exact_mod_cast (by omega : r = c.val)
        rw [v]; linarith
      have s := turnSign_sq d c
      have t : turnSign n d (c + 1) = turnSign n d c := by unfold turnSign; rw [w]
      simp only [axisSeam, h1, if_true]
      change (if r + 1 = n then (-1 : ℂ) else 1) = _
      rw [if_pos h2, t, s, one_mul]
    · have w : wraps n d (c + 1) = q - 1 := by
        refine wraps_unique (r := r + 1) ?_ (by positivity) (by omega)
        have : (c.val : ℤ) + 1 = n := by exact_mod_cast h1
        rw [v]; linarith
      simp only [axisSeam, h1, if_true]
      change (if r + 1 = n then (-1 : ℂ) else 1) = _
      rw [if_neg h2]
      unfold turnSign
      rw [w, ← hq]
      by_cases p : Even q <;> simp [Int.even_sub_one, p]
  · have v : ((c + 1 : Fin n).val : ℤ) = c.val + 1 := by
      have h : 1 < n := by omega
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; push_cast; rfl
    by_cases h2 : r + 1 = n
    · have w : wraps n d (c + 1) = q + 1 := by
        refine wraps_unique (r := 0) ?_ le_rfl (by omega)
        have : (r : ℤ) + 1 = n := by exact_mod_cast h2
        rw [v]; linarith
      simp only [axisSeam, h1, if_false]
      change (if r + 1 = n then (-1 : ℂ) else 1) = _
      rw [if_pos h2]
      unfold turnSign
      rw [w, ← hq]
      by_cases p : Even q <;> simp [Int.even_add_one, p]
    · have w : wraps n d (c + 1) = q := by
        refine wraps_unique (r := r + 1) ?_ (by positivity) (by omega)
        rw [v]; linarith
      have t : turnSign n d (c + 1) = turnSign n d c := by unfold turnSign; rw [w]
      simp only [axisSeam, h1, if_false]
      change (if r + 1 = n then (-1 : ℂ) else 1) = _
      rw [if_neg h2, t, turnSign_sq, one_mul]

/-- The translated site. -/
def shiftSite (d : Fin 4 → ℤ) : Site n ≃ Site n :=
  Equiv.prodCongr (Equiv.addRight (cls n (d 0))) (Equiv.prodCongr (Equiv.addRight (cls n (d 1)))
    (Equiv.prodCongr (Equiv.addRight (cls n (d 2))) (Equiv.addRight (cls n (d 3)))))

theorem coord_shift (d : Fin 4 → ℤ) (x : Site n) (μ : Fin 4) : coord (shiftSite d x) μ = coord x μ + cls n (d μ) := by
  fin_cases μ <;> rfl

theorem coord_advance (x : Site n) (μ ν : Fin 4) : coord (advance x μ) ν = if ν = μ then coord x ν + 1 else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, advance]

theorem site_ext {x y : Site n} (h : ∀ μ, coord x μ = coord y μ) : x = y :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

/-- **Translation by an integer vector.** -/
def translate (d : Fin 4 → ℤ) : Move n where
  site := shiftSite d
  step x μ := site_ext fun ν => by
    simp only [coord_shift, coord_advance]
    split <;> simp [add_right_comm]
  sgn x := ∏ μ, turnSign n (d μ) (coord x μ)
  sgn_sq x := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun μ _ => turnSign_sq _ _
  sgn_star x := by rw [star_prod]; exact Finset.prod_congr rfl fun μ _ => turnSign_star _ _
  seam x μ := by
    have h := axisSeam_add (d μ) (coord x μ)
    change axisSeam (coord (shiftSite d x) μ) = _ * axisSeam (coord x μ)
    rw [coord_shift, h, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
      Finset.prod_eq_one, mul_one, coord_advance, if_pos rfl]
    intro ν hν
    rw [coord_advance, if_neg (Finset.ne_of_mem_erase hν), turnSign_sq]

theorem translate_sgn (d : Fin 4 → ℤ) (x : Site n) : (translate d).sgn x = ∏ μ, turnSign n (d μ) (coord x μ) := rfl

/-- A site that does not pass the seam. -/
theorem translate_inner {d : Fin 4 → ℤ} {x : Site n}
    (h : ∀ μ, 0 ≤ ((coord x μ).val : ℤ) + d μ ∧ ((coord x μ).val : ℤ) + d μ < n) :
    (translate d).sgn x = 1 ∧ ∀ μ, ((coord ((translate d).site x) μ).val : ℤ) = (coord x μ).val + d μ := by
  have w : ∀ μ, wraps n (d μ) (coord x μ) = 0 := fun μ => wraps_unique (r := (coord x μ).val + d μ) (by ring) (h μ).1 (h μ).2
  refine ⟨by rw [translate_sgn]; exact Finset.prod_eq_one fun μ _ => by simp [turnSign, w], fun μ => ?_⟩
  change ((coord (shiftSite d x) μ).val : ℤ) = _
  rw [coord_shift, add_cls, w]; ring

end XuGap.Su2Construction.Torus
