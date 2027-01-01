import Mathlib

namespace TargetReconstruction.Cells
def flipCell (μ : Fin 4) (n : Fin 4 → ℤ) : Fin 4 → ℤ := fun ν => if ν = μ then -1 - n ν else n ν

/-!
# The chessboard estimate for different contents in many cells

The torus has `2 H` cells on each of the four axes. A tiling puts one piece in each cell, and is written as a periodic function on `ℤ⁴`.
Each piece has a kind. If a function on tilings has reflection positivity in all cell walls and is at most 1 on the tilings with one kind only,
then it is at most 1 on all tilings (`tiling_le_one`). The number `2 H` of cells need not be a power of two.
-/

open Function

namespace Board

variable {X T : Type*}

/-- A periodic function whose values have a kind. -/
structure Tiling (H : ℕ) (Ty : T → X → Prop) (a : (Fin 4 → ℤ) → X) : Prop where
  per : ∀ n q : Fin 4 → ℤ, a (fun μ => n μ + 2 * H * q μ) = a n
  kind : ∀ n, ∃ t, Ty t (a n)

/-- The upper half and its reflection. -/
def up (H : ℕ) (ρ : Fin 4 → X → X) (μ : Fin 4) (a : (Fin 4 → ℤ) → X) (n : Fin 4 → ℤ) : X :=
  if n μ % (2 * H) < H then a n else ρ μ (a (flipCell μ n))

/-- The lower half and its reflection. -/
def dn (H : ℕ) (ρ : Fin 4 → X → X) (μ : Fin 4) (a : (Fin 4 → ℤ) → X) (n : Fin 4 → ℤ) : X :=
  if (H : ℤ) ≤ n μ % (2 * H) then a n else ρ μ (a (flipCell μ n))

variable {H : ℕ} {Ty : T → X → Prop} {ρ : Fin 4 → X → X} {a : (Fin 4 → ℤ) → X}

theorem flipCell_per (μ : Fin 4) (n q : Fin 4 → ℤ) : flipCell μ (fun ν => n ν + 2 * H * q ν) =
    fun ν => flipCell μ n ν + 2 * H * (if ν = μ then -q ν else q ν) := by
  funext ν
  simp only [flipCell]
  split <;> ring

theorem Tiling.up (h : Tiling H Ty a) (hρ : ∀ μ t x, Ty t x → Ty t (ρ μ x)) (μ : Fin 4) : Tiling H Ty (up H ρ μ a) where
  per n q := by
    unfold Board.up
    beta_reduce
    rw [Int.add_mul_emod_self_left, flipCell_per, h.per, h.per]
  kind n := by
    unfold Board.up
    split
    · exact h.kind n
    · obtain ⟨t, ht⟩ := h.kind (flipCell μ n); exact ⟨t, hρ _ _ _ ht⟩

theorem Tiling.dn (h : Tiling H Ty a) (hρ : ∀ μ t x, Ty t x → Ty t (ρ μ x)) (μ : Fin 4) : Tiling H Ty (dn H ρ μ a) where
  per n q := by
    unfold Board.dn
    beta_reduce
    rw [Int.add_mul_emod_self_left, flipCell_per, h.per, h.per]
  kind n := by
    unfold Board.dn
    split
    · exact h.kind n
    · obtain ⟨t, ht⟩ := h.kind (flipCell μ n); exact ⟨t, hρ _ _ _ ht⟩

theorem Tiling.shift (h : Tiling H Ty a) (q : Fin 4 → ℤ) : Tiling H Ty fun n => a (n + q) where
  per n m := by
    rw [← h.per (n + q) m]; congr 1; funext μ; simp only [Pi.add_apply]; ring
  kind n := h.kind _

/-- One kind on the box with corner 0 and sides `b`. -/
def Pure (Ty : T → X → Prop) (b : Fin 4 → ℕ) (a : (Fin 4 → ℤ) → X) : Prop :=
  ∃ t, ∀ n : Fin 4 → ℤ, (∀ μ, 0 ≤ n μ ∧ n μ < b μ) → Ty t (a n)

/-- Reflection doubles a box, until it goes around the torus. -/
theorem Pure.double (hρ : ∀ μ t x, Ty t x → Ty t (ρ μ x)) (hH : 1 ≤ H) {b : Fin 4 → ℕ} (h : Pure Ty b a) (μ : Fin 4) :
    Pure Ty (update b μ (2 * min (b μ) H)) fun n => up H ρ μ a (n + fun ν => if ν = μ then -((min (b μ) H : ℕ) : ℤ) else 0) := by
  obtain ⟨t, h⟩ := h
  refine ⟨t, fun n hn => ?_⟩
  have h1 := hn μ
  rw [update_self] at h1
  have hc : min (b μ) H ≤ b μ := min_le_left _ _
  have hc' : min (b μ) H ≤ H := min_le_right _ _
  set c := min (b μ) H
  have h2 : ∀ ν, ν ≠ μ → 0 ≤ n ν ∧ n ν < b ν := fun ν hν => by have := hn ν; rwa [update_of_ne hν] at this
  unfold up
  beta_reduce
  split
  · next e =>
    simp only [Pi.add_apply, if_true] at e
    refine h _ fun ν => ?_
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.add_apply, if_true]
      push_cast at h1
      by_cases hl : (c : ℤ) ≤ n ν
      · omega
      · have : (n ν + -(c : ℤ)) % (2 * H) = n ν + -(c : ℤ) + 2 * H := by
          rw [← Int.add_emod_left (a := (2 * H : ℤ)), Int.emod_eq_of_lt (by omega) (by omega)]; ring
        omega
    · simp only [Pi.add_apply, if_neg hν, add_zero]; exact h2 ν hν
  · next e =>
    simp only [Pi.add_apply, if_true] at e
    refine hρ _ _ _ (h _ fun ν => ?_)
    by_cases hν : ν = μ
    · subst hν
      simp only [flipCell, Pi.add_apply, if_true]
      push_cast at h1
      by_cases hl : (c : ℤ) ≤ n ν
      · have : (n ν + -(c : ℤ)) % (2 * H) = n ν + -(c : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      · omega
    · simp only [flipCell, Pi.add_apply, if_neg hν, add_zero]; exact h2 ν hν

/-- **Chessboard estimate.** `F` is bounded, invariant under cyclic shifts and positive for the reflections in the planes at 0 and `H`.
If it is at most 1 on the tilings of one kind, it is at most 1. -/
theorem tiling_le_one {F : ((Fin 4 → ℤ) → X) → ℝ} {B : ℝ} (hH : 1 ≤ H) (hρ : ∀ μ t x, Ty t x → Ty t (ρ μ x))
    (h0 : ∀ a, Tiling H Ty a → 0 ≤ F a) (hB : ∀ a, Tiling H Ty a → F a ≤ B)
    (hs : ∀ a, Tiling H Ty a → ∀ q : Fin 4 → ℤ, F (fun n => a (n + q)) = F a)
    (hr : ∀ a, Tiling H Ty a → ∀ μ, F a ^ 2 ≤ F (up H ρ μ a) * F (dn H ρ μ a))
    (hp : ∀ a, Tiling H Ty a → (∃ t, ∀ n, Ty t (a n)) → F a ≤ 1) {a : (Fin 4 → ℤ) → X} (ha : Tiling H Ty a) : F a ≤ 1 := by
  set M := sSup {y | ∃ a, Tiling H Ty a ∧ F a = y}
  have hbd : BddAbove {y | ∃ a, Tiling H Ty a ∧ F a = y} := ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hB a ha⟩
  have hM : ∀ a, Tiling H Ty a → F a ≤ M := fun a ha => le_csSup hbd ⟨a, ha, rfl⟩
  have hM0 : 0 ≤ M := (h0 a ha).trans (hM a ha)
  let P : (Fin 4 → ℕ) → Prop := fun b => ∀ s, 0 ≤ s → (∀ a, Tiling H Ty a → Pure Ty b a → F a ≤ s) → M ≤ s
  have step : ∀ b μ, P b → P (update b μ (2 * min (b μ) H)) := by
    intro b μ hb s hs0 h
    have h1 : M ≤ √(s * M) := hb _ (Real.sqrt_nonneg _) fun a ha hpa => by
      refine Real.le_sqrt_of_sq_le ((hr a ha μ).trans ?_)
      refine mul_le_mul ?_ (hM _ (ha.dn hρ μ)) (h0 _ (ha.dn hρ μ)) hs0
      rw [← hs _ (ha.up hρ μ) fun ν => if ν = μ then -((min (b μ) H : ℕ) : ℤ) else 0]
      exact h _ ((ha.up hρ μ).shift _) (hpa.double hρ hH μ)
    rcases hM0.eq_or_lt with e | e
    · rw [← e]; exact hs0
    · have := pow_le_pow_left₀ hM0 h1 2
      rw [Real.sq_sqrt (by positivity), sq] at this
      exact le_of_mul_le_mul_right this e
  have axis : ∀ b μ, b μ = 1 → P b → P (update b μ (2 * H)) := by
    intro b μ hb hP
    have : ∀ j, P (update b μ (min (2 ^ j) (2 * H))) := by
      intro j
      induction j with
      | zero => rw [pow_zero, min_eq_left (by omega), ← hb, update_eq_self]; exact hP
      | succ j ih =>
        have := step _ μ ih
        rw [update_self, update_idem] at this
        convert this using 2
        rw [pow_succ]; omega
    have h2 := this (2 * H)
    rwa [min_eq_right (Nat.lt_two_pow_self).le] at h2
  have all : ∀ j ≤ 4, P fun μ => if μ.val < j then 2 * H else 1 := by
    intro j
    induction j with
    | zero =>
      intro _ s _ h
      refine csSup_le ⟨_, a, ha, rfl⟩ ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨t, ht⟩ := ha.kind 0
      refine h a ha ⟨t, fun n hn => ?_⟩
      have : n = 0 := by funext μ; have := hn μ; simp at this; simp; omega
      rw [this]; exact ht
    | succ j ih =>
      intro hj
      have := axis _ ⟨j, by omega⟩ (by simp) (ih (by omega))
      convert this using 1
      funext ν
      by_cases eν : ν = ⟨j, by omega⟩
      · subst eν; simp
      · have : ν.val ≠ j := fun e => eν (Fin.ext e)
        rw [update_of_ne eν]
        congr 1; simp only [eq_iff_iff]; omega
  refine (hM a ha).trans (all 4 le_rfl 1 zero_le_one fun a ha hpa => hp a ha ?_)
  obtain ⟨t, ht⟩ := hpa
  refine ⟨t, fun n => ?_⟩
  have hH' : (0 : ℤ) < 2 * H := by omega
  have e : a (fun μ => n μ % (2 * H)) = a n := by
    rw [← ha.per (fun μ => n μ % (2 * H)) fun μ => n μ / (2 * H)]
    congr 1; funext μ; exact Int.emod_add_mul_ediv _ _
  rw [← e]
  refine ht _ fun μ => ⟨Int.emod_nonneg _ hH'.ne', ?_⟩
  beta_reduce
  rw [if_pos μ.isLt]; push_cast; exact Int.emod_lt_of_pos _ hH'

end Board

end TargetReconstruction.Cells
