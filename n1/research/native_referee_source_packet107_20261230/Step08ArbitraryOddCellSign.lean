import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
namespace Paper
open scoped BigOperators
noncomputable section

/-- Every odd number of ±1 edge signs has nonzero sum. No alignment of the AP
cut to the cell boundary is assumed. -/
theorem odd_axis_sum_abs_one {b : ℕ} (hb : Odd b) (s : Fin b → ℤ)
    (hs : ∀ i, s i=1 ∨ s i= -1) : 1 ≤ |∑ i, s i| := by
  have e : (∑ i, s i) =
      (b:ℤ)-2*((Finset.univ.filter fun i => s i= -1).card:ℤ) := by
    calc
      _ = ∑ i, (1-2*(if s i= -1 then (1:ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hs i with h|h <;> simp [h]
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter]
        simp
  have nz : (∑ i, s i)≠0 := by
    rw [e]
    obtain ⟨k,hk⟩ := hb
    omega
  exact Int.one_le_abs nz

def oddGeneralCellSign {b : ℕ} (s : Fin 4 → Fin b → ℤ) (d : Fin 4 → Fin b) : ℝ :=
  ((∏ i, s i (d i) : ℤ) : ℝ)

theorem oddGeneralCellSign_abs {b : ℕ} (s : Fin 4 → Fin b → ℤ)
    (hs : ∀ i j, s i j=1 ∨ s i j= -1) (d : Fin 4 → Fin b) :
    |oddGeneralCellSign s d|=1 := by
  unfold oddGeneralCellSign
  rw [← Int.cast_abs,Finset.abs_prod]
  have e : (∏ i, |s i (d i)|)=1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rcases hs i (d i) with h|h <;> simp [h]
  rw [e,Int.cast_one]

theorem oddGeneralCellSign_sum {b : ℕ} (hb : Odd b) (s : Fin 4 → Fin b → ℤ)
    (hs : ∀ i j, s i j=1 ∨ s i j= -1) :
    1 ≤ |∑ d, oddGeneralCellSign s d| := by
  unfold oddGeneralCellSign
  rw [← Int.cast_sum, ← Int.cast_abs]
  have e : (∑ d : Fin 4 → Fin b, ∏ i, s i (d i)) =
      ∏ i, ∑ j, s i j := (Fintype.prod_sum s).symm
  rw [e,Finset.abs_prod]
  push_cast
  calc
    1 = ∏ _i : Fin 4, (1:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by
      exact_mod_cast odd_axis_sum_abs_one hb (s i) (hs i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual unsigned Q_b row uses b^-2 (unitary coisometry normalization). -/
def unsignedGeneralOddRow {b : ℕ} (s : Fin 4 → Fin b → ℤ) (v : (Fin 4 → Fin b) → E) : E :=
  ((b:ℝ)^2)⁻¹ • ∑ d, oddGeneralCellSign s d • v d

theorem odd_general_cell_root_bound {b : ℕ} (hb : Odd b)
    (s : Fin 4 → Fin b → ℤ) (hs : ∀ i j, s i j=1 ∨ s i j= -1)
    (v : (Fin 4 → Fin b) → E) (r : E) :
    ‖r‖ ≤ (b:ℝ)^2*‖unsignedGeneralOddRow s v‖ + ∑ d, ‖v d-r‖ := by
  have hbpos : 0<b := hb.pos
  have hb0 : (b:ℝ)≠0 := by exact_mod_cast hbpos.ne'
  have hb2 : (b:ℝ)^2≠0 := pow_ne_zero _ hb0
  have e : (∑ d, oddGeneralCellSign s d) • r =
      (b:ℝ)^2 • unsignedGeneralOddRow s v -
      ∑ d, oddGeneralCellSign s d • (v d-r) := by
    unfold unsignedGeneralOddRow
    rw [smul_smul,mul_inv_cancel₀ hb2,one_smul]
    simp only [smul_sub,Finset.sum_sub_distrib,sub_sub_cancel,Finset.sum_smul]
  have h := norm_sub_le ((b:ℝ)^2 • unsignedGeneralOddRow s v)
    (∑ d, oddGeneralCellSign s d • (v d-r))
  rw [← e,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (b:ℝ))] at h
  have h1 := oddGeneralCellSign_sum hb s hs
  have h2 := norm_sum_le (Finset.univ : Finset (Fin 4 → Fin b))
    (fun d => oddGeneralCellSign s d • (v d-r))
  simp only [norm_smul,Real.norm_eq_abs,oddGeneralCellSign_abs s hs,one_mul] at h2
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg r)]

#print axioms odd_axis_sum_abs_one
#print axioms oddGeneralCellSign_abs
#print axioms oddGeneralCellSign_sum
#print axioms odd_general_cell_root_bound
end
end Paper
