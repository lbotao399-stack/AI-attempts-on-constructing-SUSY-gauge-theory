import ChargeCoreAll
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A compact smooth partition on the spatial lattice. The one-coordinate
cutoff is a first difference, so the two possible translates telescope. -/
set_option autoImplicit false
namespace Paper
open scoped ContDiff
noncomputable section

private def tileStep (t : ℝ) : ℝ :=
  Real.smoothTransition (t+1) - Real.smoothTransition t

private theorem tileStep_lt_one {t : ℝ} (h : tileStep t ≠ 0) : ‖t‖ < 1 := by
  rw [Real.norm_eq_abs,abs_lt]
  constructor
  · by_contra! he
    exact h (by rw [tileStep,Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_self])
  · by_contra! he
    exact h (by rw [tileStep,Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le he,sub_self])

private theorem tileStep_sum (t : ℝ) :
    ∑ i ∈ ({⌊t⌋,⌊t⌋+1} : Finset ℤ), tileStep (t-i) = 1 := by
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  rw [Finset.sum_insert (by simp),Finset.sum_singleton,tileStep,tileStep]
  push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - ↑⌊t⌋ + 1),
    Real.smoothTransition.zero_of_nonpos (by linarith : t - (↑⌊t⌋ + 1) ≤ 0),
    show t - ((⌊t⌋:ℝ)+1)+1=t-⌊t⌋ by ring]
  ring

theorem spatial_tile :
    ∃ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧
      tsupport φ ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 2 ∧
      ∀ S : Finset (Fin 3 → ℤ), ∀ x : Fin 3 → ℝ,
        (∀ i : Fin 3 → ℤ, ‖x-(fun j => (i j:ℝ))‖ ≤ 2 → i ∈ S) →
        (∑ i ∈ S, φ (x-(fun j => (i j:ℝ)))) = 1 := by
  classical
  let φ := fun x : Fin 3 → ℝ => ∏ j, tileStep (x j)
  have hφ {x : Fin 3 → ℝ} (h : φ x ≠ 0) (j : Fin 3) : ‖x j‖ < 1 :=
    tileStep_lt_one (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _))
  refine ⟨φ,?_,?_,?_⟩
  · refine contDiff_prod fun j _ => ?_
    have hx : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => x j) := by fun_prop
    exact (Real.smoothTransition.contDiff.comp (hx.add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp hx)
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    exact (hφ hx j).le.trans (by norm_num)
  intro S x hs
  let t := fun j : Fin 3 => ({⌊x j⌋,⌊x j⌋+1} : Finset ℤ)
  have hsub : Fintype.piFinset t ⊆ S := by
    intro i hi
    apply hs
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    have h := Fintype.mem_piFinset.mp hi j
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at h
    have hl := Int.floor_le (x j)
    have hu := Int.lt_floor_add_one (x j)
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    rcases h with h|h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  rw [← Finset.sum_subset hsub]
  · change (∑ i ∈ Fintype.piFinset t, ∏ j, tileStep (x j - (i j : ℝ))) = 1
    rw [← Finset.prod_univ_sum t (fun j k => tileStep (x j - k))]
    exact Finset.prod_eq_one fun j _ => tileStep_sum (x j)
  · intro i _ hi
    by_contra hn
    apply hi
    rw [Fintype.mem_piFinset]
    intro j
    simp only [t,Finset.mem_insert,Finset.mem_singleton]
    have he := hφ hn j
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at he
    have hl := Int.floor_le (x j)
    have hu := Int.lt_floor_add_one (x j)
    have hlo : ⌊x j⌋ < i j + 1 := by
      exact_mod_cast (show (⌊x j⌋:ℝ) < i j + (1:ℝ) by linarith)
    have hhi : i j < ⌊x j⌋ + 2 := by
      exact_mod_cast (show (i j : ℝ) < ⌊x j⌋ + (2:ℝ) by linarith)
    omega

end
end Paper
