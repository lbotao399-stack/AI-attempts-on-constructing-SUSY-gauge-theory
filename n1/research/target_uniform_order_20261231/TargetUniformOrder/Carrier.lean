import TargetReconstruction.OneSequence

/-! The closed space of tests supported in a fixed compact set. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev TestSpace (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := 𝓢(X, ℂ)
abbrev Orders := Finset (ℕ × ℕ)

def gauge (s : Orders) : Seminorm ℂ (TestSpace X) :=
  s.sup (schwartzSeminormFamily ℂ X ℂ)

theorem gauge_continuous (s : Orders) : Continuous (gauge (X := X) s) :=
  Seminorm.continuous_finsetSup (fun i _ => (schwartz_withSeminorms ℂ X ℂ).continuous_seminorm i)

def testsOn (K : Set X) : Set (TestSpace X) := {f | tsupport f ⊆ K}

theorem support_zero (K : Set X) : (0 : TestSpace X) ∈ testsOn K := by
  change tsupport (fun _ : X => (0:ℂ)) ⊆ K
  simp

theorem outside {K : Set X} (h : IsClosed K) (f : TestSpace X) :
    f ∈ testsOn K ↔ ∀ x, x ∉ K → f x = 0 := by
  constructor
  · intro hf x hx
    exact image_eq_zero_of_notMem_tsupport (fun h' => hx (hf h'))
  intro e
  refine closure_minimal ?_ h
  intro x hx
  by_contra ha
  exact hx (e x ha)

theorem closed_tests {K : Set X} (h : IsClosed K) : IsClosed (testsOn K) := by
  have e : testsOn K = ⋂ (x : X) (_ : x ∉ K), {f : TestSpace X | f x = 0} := by
    ext
    simp only [mem_iInter,mem_setOf_eq,outside h]
  rw [e]
  apply isClosed_iInter
  intro x
  refine isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (show Continuous (fun g : BoundedContinuousFunction X ℂ => g x) from continuous_eval_const x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ X ℂ).continuous

theorem supported_scale {K : Set X} (h : IsClosed K) {f : TestSpace X} (hf : f ∈ testsOn K)
    (c : ℂ) : c • f ∈ testsOn K := by
  refine (outside h _).mpr fun x hx => ?_
  rw [smul_apply,(outside h _).mp hf x hx,smul_zero]

end
end TargetReconstruction.UniformOrder
