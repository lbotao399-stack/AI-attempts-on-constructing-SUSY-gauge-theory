import FdProduct

/-!
# Schwartz tail estimate with an explicit inverse radius
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem tail_bound {u : ℕ → Test} (a : UniformCut u) (f : Test) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      SchwartzMap.seminorm ℂ k j (truncate (u n) f - f) ≤ C / ((n : ℝ) + 1) := by
  obtain ⟨D,d,h⟩ := weighted a f (k+1) j
  have s := add_nonneg d (apply_nonneg (SchwartzMap.seminorm ℂ (k+1) j : Seminorm ℂ Test) f)
  refine ⟨_,s,fun n => ?_⟩
  let g := truncate (u n) f
  have q : tsupport (g - f : Test) ⊆ {x : E4 | (n : ℝ) + 1 ≤ ‖x‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro x e
    by_contra r
    have m : ‖x‖ < (n : ℝ) + 1 := lt_of_not_ge r
    apply e
    change u n x * f x - f x = 0
    rw [a.2.1 n x m,one_mul,sub_self]
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro x
  by_cases y : iteratedFDeriv ℝ j (g - f : Test) x = 0
  · change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (g - f : Test) x‖ ≤ _
    rw [y,norm_zero,mul_zero]
    positivity
  have w : (n : ℝ) + 1 ≤ ‖x‖ := q (support_iteratedFDeriv_subset (𝕜 := ℝ) j y)
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  refine (mul_le_mul_of_nonneg_left w (by positivity)).trans ?_
  rw [mul_right_comm,← pow_succ]
  change ‖x‖ ^ (k+1) * ‖iteratedFDeriv ℝ j ((g : E4 → ℂ) - (f : E4 → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (g.smooth j).contDiffAt (f.smooth j).contDiffAt]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add ((SchwartzMap.le_seminorm ℂ (k+1) j g x).trans (h n))
    (SchwartzMap.le_seminorm ℂ (k+1) j f x)

#print axioms FieldReconstruction.tail_bound
end FieldReconstruction
