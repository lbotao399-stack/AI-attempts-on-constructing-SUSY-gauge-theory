import VisibleModes.VisibleProfiles

/-! All separated pairs at once. Uniform in their unknown
deterministic subtractions, even when they vary with the cutoff. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {d : ℕ}

def visible_choice (v : Fin d → Fin 3 → ℂ) (u : Fin d → Fin 3) :=
  ∏ i, v i (u i)

theorem visible_choice_unit (v : Fin d → Fin 3 → ℂ)
    (h : ∀ i, v i ⬝ᵥ conjugated (v i) = 1) :
    ∑ u, visible_choice v u * conj (visible_choice v u) = 1 := by
  calc
    _ = ∑ u : Fin d → Fin 3, ∏ i : Fin d, (v i (u i) * conj (v i (u i))) := by
      simp only [visible_choice,map_prod,Finset.prod_mul_distrib]
    _ = ∏ i : Fin d, ∑ j : Fin 3, v i j * conj (v i j) := by
      simpa using Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 3))
        (fun i : Fin d => fun j : Fin 3 => v i j * conj (v i j))
    _ = 1 := Finset.prod_eq_one fun i _ => h i

theorem visible_choice_cap (v : Fin d → Fin 3 → ℂ) (h : ∀ i j, ‖v i j‖ ≤ 1)
    (u : Fin d → Fin 3) : ‖visible_choice v u‖ ≤ 1 := by
  rw [visible_choice,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => h i (u i))

def visible_mix (w : (Fin d → Fin 3) → ℂ) (G : Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ) :=
  ∑ u, ∑ v, (w u * conj (w v)) * G u v

theorem visible_diagonal (w : (Fin d → Fin 3) → ℂ)
    (hw : ∑ u, w u * conj (w u) = 1) (z : ℂ) :
    visible_mix w (z • 1) = z := by
  simp only [visible_mix,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.sum_mul,hw,one_mul]

theorem visible_uniform (w : (Fin d → Fin 3) → ℂ) (hw : ∀ u, ‖w u‖ ≤ 1)
    (G : Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ) (E : ℝ) (he : ∀ i j, ‖G i j‖ ≤ E) :
    ‖visible_mix w G‖ ≤ (3:ℝ)^d * ((3:ℝ)^d * E) := by
  calc
    _ ≤ ∑ _u : Fin d → Fin 3, ∑ _v : Fin d → Fin 3, E := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ (hw u) (norm_nonneg _) (hw v))).trans (he u v)
    _ = _ := by simp [Fintype.card_fun]

#print axioms XuGap.visible_choice
#print axioms XuGap.visible_choice_unit
#print axioms XuGap.visible_choice_cap
#print axioms XuGap.visible_mix
#print axioms XuGap.visible_diagonal
#print axioms XuGap.visible_uniform
end XuGap
