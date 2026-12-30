import Paper.Target
import Mathlib.MeasureTheory.Integral.Pi

namespace Paper.TargetBoundaryAux
open MeasureTheory Matrix
open scoped SchwartzMap
noncomputable section

/-- The exact product test in `IsWightman.boundary` is integrable before inserting the
    analytic value, for every finite list of actual target Schwartz fields. -/
theorem productTest_integrable {k : ℕ} (h : Fin k → 𝓢(Space,ℂ)) :
    Integrable (fun x : Fin k → Space => ∏ j, h j (x j)) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun j => (h j).integrable)

/-- The actual heat-sandwich uniform point bound yields the exact absolute integrability
    conjunct of the target boundary condition. The bound and continuity are the analytic
    source input, not assumed for arbitrary QuantumTheory. -/
theorem boundary_integrable_of_uniform_bound (T : QuantumTheory) {k : ℕ}
    (l : Fin k → Field) (h : Fin k → 𝓢(Space,ℂ)) (ε M : ℝ)
    (hc : Continuous (fun x : Fin k → Space => T.continued l (shifted ε x)))
    (hb : ∀ x : Fin k → Space, ‖T.continued l (shifted ε x)‖ ≤ M) :
    Integrable (fun x : Fin k → Space => (∏ j, h j (x j)) * T.continued l (shifted ε x)) := by
  have hp := productTest_integrable h
  have hcp : Continuous (fun x : Fin k → Space => ∏ j, h j (x j)) := by
    exact continuous_finsetProd _ (fun j _ => (h j).continuous.comp (continuous_apply j))
  apply ((hp.norm).mul_const M).mono' (hcp.mul hc).aestronglyMeasurable
  filter_upwards [] with x
  change ‖(∏ j, h j (x j)) * T.continued l (shifted ε x)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

/-- The literal positive shift in the target lies in its strict primitive tube. -/
theorem shifted_mem_tube {k : ℕ} (ε : ℝ) (he : 0 < ε) (x : Fin k → Space) :
    shifted ε x ∈ tube k := by
  intro i j hij
  have hv : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hn : ε * ((i.val : ℝ) - j.val) < 0 :=
    mul_neg_of_pos_of_neg he (sub_neg.mpr hv)
  have hs (μ : Fin 4) :
      (shifted ε x i μ - shifted ε x j μ).im =
        if μ = 3 then ε * ((i.val : ℝ) - j.val) else 0 := by
    by_cases hm : μ = 3
    · subst μ
      simp [shifted, Complex.sub_im, Complex.mul_im]
      ring
    · simp [shifted, hm, Complex.sub_im]
  constructor
  · simpa [hs] using hn
  · simp [lorentzForm, hs, metric]
    exact ⟨ne_of_gt he, ne_of_lt (sub_neg.mpr hv)⟩

lemma shifted_continuous {k : ℕ} (ε : ℝ) :
    Continuous (shifted (k:=k) ε) := by
  unfold shifted
  fun_prop

/-- For the actual tube-analytic source with a finite uniform heat bound at this positive shift,
    the literal target's integrability obligation follows. -/
theorem boundary_integrable_of_analytic_bound (T : QuantumTheory) {k : ℕ}
    (l : Fin k → Field) (h : Fin k → 𝓢(Space,ℂ)) (ε M : ℝ) (he : 0 < ε)
    (ha : DifferentiableOn ℂ (T.continued l) (tube k))
    (hb : ∀ x : Fin k → Space, ‖T.continued l (shifted ε x)‖ ≤ M) :
    Integrable (fun x : Fin k → Space => (∏ j, h j (x j)) * T.continued l (shifted ε x)) := by
  apply boundary_integrable_of_uniform_bound T l h ε M _ hb
  exact ha.continuousOn.comp_continuous (shifted_continuous ε) (fun x => shifted_mem_tube ε he x)

#print axioms productTest_integrable
#print axioms boundary_integrable_of_uniform_bound
#print axioms shifted_mem_tube
#print axioms boundary_integrable_of_analytic_bound
end
end Paper.TargetBoundaryAux
