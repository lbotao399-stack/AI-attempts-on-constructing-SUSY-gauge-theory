import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Preliminary analytic client for the Step16 proof package. This module
does not yet import Paper.Target: the exact lattice-coefficient linkage
and physical bounds must be supplied separately. -/
open Filter
open scoped Topology BigOperators SchwartzMap
noncomputable section
namespace Step16Prep

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuity of a finite lattice evaluation sum, with arbitrary complex
coefficients (signs, saturation, and normalization are not removed). -/
def finiteEvaluation {I : Type*} [Fintype I] (p : I → X) (w : I → ℂ) :
    𝓢(X, ℂ) →L[ℂ] ℂ := by
  classical
  refine SchwartzMap.mkCLMtoNormedSpace (fun f => ∑ i, w i * f (p i)) ?_ ?_ ?_
  · intro f g
    simp only [add_apply, mul_add, Finset.sum_add_distrib]
  · intro a f
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · refine ⟨{(0,0)}, ∑ i, ‖w i‖, by positivity, ?_⟩
    intro f
    simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply]
    calc
      ‖∑ i, w i * f (p i)‖ ≤ ∑ i, ‖w i * f (p i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖w i‖ * SchwartzMap.seminorm ℂ 0 0 f := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f (p i)) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]

/-- A genuine pointwise limit with a common finite Schwartz seminorm
bound defines a continuous linear functional. There is no compactness
or physical estimate asserted by this theorem itself. -/
def temperedLimit (F : ℕ → 𝓢(X, ℂ) →L[ℂ] ℂ)
    (L : 𝓢(X, ℂ) → ℂ)
    (hlim : ∀ f, Tendsto (fun n => F n f) atTop (𝓝 (L f)))
    (s : Finset (ℕ × ℕ)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n f, ‖F n f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ X ℂ) f) :
    𝓢(X, ℂ) →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace L ?_ ?_ ⟨s,C,hC,?_⟩
  · intro f g
    apply tendsto_nhds_unique (hlim (f+g))
    simpa only [map_add] using (hlim f).add (hlim g)
  · intro a f
    apply tendsto_nhds_unique (hlim (a • f))
    simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using tendsto_const_nhds.mul (hlim f)
  · intro f
    exact le_of_tendsto' (hlim f).norm (fun n => hbound n f)

/-- For volume limits the onset may depend on the test, as long as the
finite family of seminorms and constant are uniform. This avoids forcing
a uniform finite-volume onset across all translated supports. -/
def temperedLimitEventually (F : ℕ → 𝓢(X, ℂ) →L[ℂ] ℂ)
    (L : 𝓢(X, ℂ) → ℂ)
    (hlim : ∀ f, Tendsto (fun n => F n f) atTop (𝓝 (L f)))
    (s : Finset (ℕ × ℕ)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f, ∀ᶠ n in atTop, ‖F n f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ X ℂ) f) :
    𝓢(X, ℂ) →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace L ?_ ?_ ⟨s,C,hC,?_⟩
  · intro f g
    apply tendsto_nhds_unique (hlim (f+g))
    simpa only [map_add] using (hlim f).add (hlim g)
  · intro a f
    apply tendsto_nhds_unique (hlim (a • f))
    simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using tendsto_const_nhds.mul (hlim f)
  · intro f
    exact le_of_tendsto (hlim f).norm (hbound f)

#print axioms temperedLimitEventually
#print axioms finiteEvaluation
#print axioms temperedLimit
end Step16Prep
