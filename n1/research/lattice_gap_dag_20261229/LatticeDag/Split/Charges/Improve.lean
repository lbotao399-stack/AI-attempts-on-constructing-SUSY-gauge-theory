import LatticeDag.Charges

/-!
# The improvement `(ε_{αb} ∂_{βb'} + ε_{βb} ∂_{αb'}) φ̄`

Linear algebra of vector and bispinor components for `WardMultiplet.lean`: the tensor is antisymmetric, and the equation
(22) of [OA Supercharge algebra, Theorem 2] follows from the gamma trace and the antisymmetry of `Q Q R`.
-/

noncomputable section

open scoped ComplexConjugate
open Complex Matrix GoT GoT.Theory

namespace LatticeDag.WardLabels

/-! ## Algebra of components -/

section algebra
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem comp_eq {X Y : Fin 4 → M} (h : ∀ a b, ∑ μ, tm μ a b • X μ = ∑ μ, tm μ a b • Y μ) (μ) : X μ = Y μ := by
  have : (fun μ => X μ - Y μ) μ = 0 := LocalStress.components (X := fun μ => X μ - Y μ) (fun a b => by
    simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]) μ
  exact sub_eq_zero.1 this

/-- The antisymmetric tensor of `ε_{αb} t^ρ_{βb'} + ε_{βb} t^ρ_{αb'}`. -/
def sd (α β : Fin 2) (ρ μ : Fin 4) : ℂ :=
  1 / 2 * ∑ b, ∑ b', conj (tm μ b b') * (eps α b * tm ρ β b' + eps β b * tm ρ α b')

/-- The mirror. -/
def sdb (α β : Fin 2) (ρ μ : Fin 4) : ℂ :=
  1 / 2 * ∑ b, ∑ b', conj (tm μ b b') * (epsd α b' * tm ρ b β + epsd β b' * tm ρ b α)

set_option maxHeartbeats 4000000 in
theorem sd_anti (α β ρ μ) : sd α β ρ μ = -sd α β μ ρ := by
  fin_cases α <;> fin_cases β <;> fin_cases ρ <;> fin_cases μ <;> dsimp only <;>
    simp [sd, tm, pauli, eps, Matrix.one_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 4000000 in
theorem sdb_anti (α β ρ μ) : sdb α β ρ μ = -sdb α β μ ρ := by
  fin_cases α <;> fin_cases β <;> fin_cases ρ <;> fin_cases μ <;> dsimp only <;>
    simp [sdb, tm, pauli, eps, epsd, Matrix.one_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

theorem complete (b b' c c' : Fin 2) : ∑ μ, tm μ b b' * conj (tm μ c c') = if b = c ∧ b' = c' then 2 else 0 := by
  fin_cases b <;> fin_cases b' <;> fin_cases c <;> fin_cases c' <;>
    simp [tm, pauli, Fin.sum_univ_four] <;> ring_nf

theorem sd_comp (α β ρ b b') : ∑ μ, tm μ b b' * sd α β ρ μ = eps α b * tm ρ β b' + eps β b * tm ρ α b' := by
  have : ∑ μ, tm μ b b' * sd α β ρ μ = 1 / 2 * ∑ c, ∑ c', (∑ μ, tm μ b b' * conj (tm μ c c')) *
      (eps α c * tm ρ β c' + eps β c * tm ρ α c') := by
    simp only [sd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [this]; simp only [complete]
  fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]

theorem sdb_comp (α β ρ b b') : ∑ μ, tm μ b b' * sdb α β ρ μ = epsd α b' * tm ρ b β + epsd β b' * tm ρ b α := by
  have : ∑ μ, tm μ b b' * sdb α β ρ μ = 1 / 2 * ∑ c, ∑ c', (∑ μ, tm μ b b' * conj (tm μ c c')) *
      (epsd α c' * tm ρ c β + epsd β c' * tm ρ c α) := by
    simp only [sdb, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [this]; simp only [complete]
  fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]

/-- `D β α b` is `Q_β J_{b α}`. If its part from `Q_β Q_α R` is antisymmetric, it is the improvement of the note. -/
theorem solve {D S : Fin 2 → Fin 2 → Fin 2 → M} {u : Fin 2 → M} {r : ℂ}
    (hS : ∀ β α b, D β α b = S β α b + (4 * r / 3 * eps α b) • u β) (as : ∀ β α b, S β α b + S α β b = 0)
    (tr : ∀ β α b, D β α b - D β b α = (2 * r * eps α b) • u β) (β α b) :
    D β α b = (2 * r / 3) • (eps α b • u β + eps β b • u α) := by
  have z (α b) : S α α b = 0 := by
    have := as α α b
    rw [← two_smul ℂ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have dd (α b) : D α α b = (4 * r / 3 * eps α b) • u α := by rw [hS, z, zero_add]
  have sw (β α b) : D β α b = (4 * r / 3 * eps α b) • u β + (4 * r / 3 * eps β b) • u α - D α β b := by
    have e := as β α b
    rw [hS β α b, hS α β b, eq_neg_of_add_eq_zero_left e]; abel
  have key (β α) (ne : β ≠ α) : D β α β = (4 * r / 3 * eps α β) • u β + (4 * r / 3 * eps β β) • u α -
      ((2 * r * eps β β) • u α + D α β β) := by
    rw [sw]; congr 1; have := tr α β β; rw [sub_self] at this; rw [← this, zero_add]
  have k2 (β α) : D β α α = D β α α := rfl
  have t (β α b) : D β α b = (2 * r * eps α b) • u β + D β b α := by rw [← tr]; abel
  fin_cases β <;> fin_cases α <;> fin_cases b
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [dd]; module
  · rw [dd]; module
  · rw [t, dd]; simp [eps]; module
  · rw [sw, t, dd]; simp [eps]; module
  · rw [sw, t, dd]; simp [eps]; module
  · rw [t, dd]; simp [eps]; module
  · rw [dd]; module
  · rw [dd]; module

end algebra

end LatticeDag.WardLabels
