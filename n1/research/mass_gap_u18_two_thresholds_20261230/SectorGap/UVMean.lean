import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sparse finite averages of a family of vectors

Only upper bounds on real parts of inner products are required.
For a fixed spacing and a fixed number of vectors the onset of the
bound is allowed to depend on every index. No uniform cluster rate.
-/

noncomputable section
open scoped InnerProductSpace Topology
open Filter

namespace SectorGap.UV

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem re_diag (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem finite_mean {n : ℕ} (p : 0 < n) (v : Fin n → H) {C : ℝ}
    (diag : ∀ i, ‖v i‖ ^ 2 ≤ C)
    (off : ∀ i j, i < j → (⟪v i,v j⟫_ℂ).re ≤ (n : ℝ)⁻¹) :
    ‖(n : ℂ)⁻¹ • ∑ j, v j‖ ^ 2 ≤ (C + 1) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast p
  have row (i) : ∑ j, (⟪v i,v j⟫_ℂ).re ≤ C + 1 := by
    calc
      _ ≤ ∑ j : Fin n, ((if i = j then C else 0) + (n : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases e : i = j
        · subst j
          rw [re_diag,if_pos rfl]
          exact (diag i).trans (le_add_of_nonneg_right (inv_nonneg.mpr hn.le))
        rw [if_neg e, zero_add]
        rcases lt_or_gt_of_ne e with k | k
        · exact off i j k
        · rw [← inner_conj_symm,Complex.conj_re]
          exact off j i k
      _ = C + 1 := by
        rw [Finset.sum_add_distrib]
        simp [hn.ne']
  have full : ‖∑ j, v j‖ ^ 2 ≤ n * (C + 1) := by
    rw [← re_diag,sum_inner]
    simp only [inner_sum,Complex.re_sum]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => row i)
  rw [norm_smul,norm_inv,Complex.norm_natCast,mul_pow]
  refine (mul_le_mul_of_nonneg_left full (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- First take q large on a fixed array, then let the spacing and size grow. -/
theorem sparse_mean {Z : ℕ → ℕ → H} {C : ℝ}
    (diag : ∀ i, ∀ᶠ q in atTop, ‖Z q i‖ ^ 2 ≤ C)
    (cluster : ∀ ε > 0, ∃ K : ℕ, ∀ i j, i + K ≤ j →
      ∀ᶠ q in atTop, (⟪Z q i,Z q j⟫_ℂ).re ≤ ε)
    (n : ℕ) (p : 0 < n) :
    ∃ K : ℕ, ∀ᶠ q in atTop,
      ‖(n : ℂ)⁻¹ • ∑ j : Fin n, Z q (j.val * K)‖ ^ 2 ≤ (C + 1) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast p
  obtain ⟨K,hK⟩ := cluster _ (inv_pos.mpr hn)
  refine ⟨K,?_⟩
  have s : ∀ᶠ q in atTop, ∀ i : Fin n, ‖Z q (i.val * K)‖ ^ 2 ≤ C :=
    eventually_all.mpr fun _ => diag _
  have t : ∀ᶠ q in atTop, ∀ i j : Fin n, i < j →
      (⟪Z q (i.val * K), Z q (j.val * K)⟫_ℂ).re ≤ (n : ℝ)⁻¹ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have ij := Nat.mul_le_mul_right K (show i.val + 1 ≤ j.val from h)
      rw [Nat.succ_mul] at ij
      exact (hK _ _ ij).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ l => (h l).elim
  filter_upwards [s,t] with q h k
  exact finite_mean p (fun i => Z q (i.val * K)) h k

end SectorGap.UV
#print axioms SectorGap.UV.finite_mean
#print axioms SectorGap.UV.sparse_mean
