Exact Lean v4.32 trust-zero warningsAsError exit 0. Finite odd-cell AP mathematical kernel, factorized 3×3×3×3 sign product, real Hilbert row coefficient 1/9, arbitrary factorized ±1, root bound and squared local Poincare with common signed path deviation bound B. Actual source path sign and transport recognition separate, not full native gluino form theorem. Exact SHA and source/log:
a730ddf54dd2fa2f4c1c1264eaadb3e225e8300a51af529d01aceecd13d776f8  t06-uv20/donor/Step08OddCellSign.lean
c155d673c6986c6f091a13f388f79168cd2af79775d4f81771c6f4c8ed2220a2  t06-uv20/donor/Step08OddCellSign.olean
b88f05c309823910caf43e34aeca598cdca84330c1fcb9f98f6a5c168a45e1b0  t06-uv20/donor/step08-odd-cell-sign-replay.log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace Paper
noncomputable section

def oddCellSign (s : Fin 4 → Fin 3 → ℝ) (d : Fin 4 → Fin 3) : ℝ :=
  ∏ i, s i (d i)

theorem oddCellSign_abs (s : Fin 4 → Fin 3 → ℝ)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1) (d : Fin 4 → Fin 3) :
    |oddCellSign s d| = 1 := by
  rw [oddCellSign, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  rcases hs i (d i) with h|h <;> simp [h]

theorem oddCellSign_sum (s : Fin 4 → Fin 3 → ℝ)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1) :
    1 ≤ |∑ d, oddCellSign s d| := by
  rw [show (∑ d, oddCellSign s d) = ∏ i, ∑ j, s i j from (Fintype.prod_sum s).symm,
    Finset.abs_prod]
  have h (i : Fin 4) : 1 ≤ |∑ j, s i j| := by
    rw [Fin.sum_univ_three]
    rcases hs i 0 with h0|h0 <;> rcases hs i 1 with h1|h1 <;>
      rcases hs i 2 with h2|h2 <;> norm_num [h0,h1,h2]
  calc
    1 = ∏ _i : Fin 4, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => h i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual unsigned row: 1/9, not the normalized cell mean 1/81. -/
def unsignedOddRow (s : Fin 4 → Fin 3 → ℝ) (v : (Fin 4 → Fin 3) → E) : E :=
  (1/9 : ℝ) • ∑ d, oddCellSign s d • v d

theorem oddCell_root_bound (s : Fin 4 → Fin 3 → ℝ)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1)
    (v : (Fin 4 → Fin 3) → E) (r : E) :
    ‖r‖ ≤ 9 * ‖unsignedOddRow s v‖ + ∑ d, ‖v d - r‖ := by
  have e : (∑ d, oddCellSign s d) • r =
      (9 : ℝ) • unsignedOddRow s v - ∑ d, oddCellSign s d • (v d-r) := by
    unfold unsignedOddRow
    rw [smul_smul]
    norm_num
    simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_smul]
  have h := norm_sub_le ((9 : ℝ) • unsignedOddRow s v)
      (∑ d, oddCellSign s d • (v d-r))
  rw [← e, norm_smul, Real.norm_eq_abs, norm_smul] at h
  have h1 := oddCellSign_sum s hs
  have h2 := norm_sum_le (Finset.univ : Finset (Fin 4 → Fin 3))
    (fun d => oddCellSign s d • (v d-r))
  simp only [norm_smul, Real.norm_eq_abs, oddCellSign_abs s hs, one_mul] at h2
  norm_num at h
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg r)]

/-- Finite root-coordinate Poincaré with the actual 1/9 row and a common path bound. -/
theorem oddCell_poincare (s : Fin 4 → Fin 3 → ℝ)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1)
    (v : (Fin 4 → Fin 3) → E) (r : E) (B : ℝ) (_hB : 0 ≤ B)
    (hv : ∀ d, ‖v d-r‖ ≤ B) :
    (∑ d, ‖v d‖^2) ≤ 26244 * ‖unsignedOddRow s v‖^2 +
      (4 * 81^3 + 2*81) * B^2 := by
  have card : (Finset.univ : Finset (Fin 4 → Fin 3)).card=81 := by simp
  have hsum : (∑ d, ‖v d-r‖) ≤ 81*B := by
    calc
      _ ≤ ∑ _d : Fin 4 → Fin 3, B := Finset.sum_le_sum (fun d _ => hv d)
      _ = _ := by rw [Finset.sum_const, card, nsmul_eq_mul]; norm_num
  have hr : ‖r‖ ≤ 9*‖unsignedOddRow s v‖+81*B :=
    (oddCell_root_bound s hs v r).trans (by linarith)
  have hr2 : ‖r‖^2 ≤ 162*‖unsignedOddRow s v‖^2+13122*B^2 := by
    have z := pow_le_pow_left₀ (norm_nonneg r) hr 2
    nlinarith [sq_nonneg (9*‖unsignedOddRow s v‖-81*B)]
  have hpoint (d : Fin 4 → Fin 3) : ‖v d‖^2 ≤ 2*B^2+2*‖r‖^2 := by
    have z : ‖v d‖ ≤ B+‖r‖ := (norm_le_norm_sub_add (v d) r).trans (by linarith [hv d])
    have z2 := pow_le_pow_left₀ (norm_nonneg (v d)) z 2
    nlinarith [sq_nonneg (B-‖r‖)]
  calc
    _ ≤ ∑ _d : Fin 4 → Fin 3, (2*B^2+2*‖r‖^2) :=
      Finset.sum_le_sum (fun d _ => hpoint d)
    _ = 81*(2*B^2+2*‖r‖^2) := by rw [Finset.sum_const, card, nsmul_eq_mul]; norm_num
    _ ≤ _ := by linarith

#print axioms oddCell_poincare
#print axioms oddCellSign_abs
#print axioms oddCellSign_sum
#print axioms oddCell_root_bound
end
end Paper
'Paper.oddCell_poincare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.oddCellSign_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.oddCellSign_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.oddCell_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
