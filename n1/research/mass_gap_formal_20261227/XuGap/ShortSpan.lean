import XuGap.PositiveBoundary
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Approximating a full half-line spectral orbit by short translates

The quotient is taken in the prescribed Banach norm before making any
choices of coefficients. In the family application this gives one list
of shifts for the whole family, with no dependence on the regulator.
-/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap

abbrev ShortShift (r : ℝ) := {x : ℝ // |x| < r}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {r : ℝ} {f : ℂ → E}

def shortSum (c : ShortShift r →₀ ℂ) (u : ℝ → E) : E :=
  ∑ t ∈ c.support, c t • u t.val

theorem edge_span (hf : DifferentiableOn ℂ f upperEdge) (hr : 0 < r)
    (a : ℝ → ℂ) (ha : Integrable (fun t : ℝ => a t • f ↑t)) :
    (∫ t : ℝ, a t • f ↑t) ∈ closure
      (↑(Submodule.span ℂ (range (fun t : ShortShift r => f t.val))) : Set E) := by
  let W := Submodule.span ℂ (range (fun t : ShortShift r => f t.val))
  let M := W.topologicalClosure
  letI : IsClosed (M : Set E) := W.isClosed_topologicalClosure
  let q : E →L[ℂ] (E ⧸ M) := M.mkQ.mkContinuous 1
    (fun v => by simpa using Submodule.Quotient.norm_mk_le M v)
  have hq (x : E) : q x = 0 ↔ x ∈ M := by
    change x ∈ LinearMap.ker M.mkQ ↔ _
    rw [Submodule.ker_mkQ]
  have hd : DifferentiableOn ℂ (q ∘ f) upperEdge :=
    q.differentiable.comp_differentiableOn hf
  have hz (y : ℝ) (hy : |y| < r) : (q ∘ f) y = 0 := by
    apply (hq _).mpr
    apply W.le_topologicalClosure
    exact Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩
  have he (x : ℝ) : q (f x) = 0 := one_sided_unique hd hr hz x
  apply (hq _).mp
  rw [← q.integral_comp_comm ha]
  simp only [map_smul,he,smul_zero,integral_zero]

theorem finite_short_shifts (hf : DifferentiableOn ℂ f upperEdge) (hr : 0 < r)
    (a : ℝ → ℂ) (ha : Integrable (fun t : ℝ => a t • f ↑t)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ShortShift r →₀ ℂ,
      ‖(∫ t : ℝ, a t • f ↑t) - shortSum c (fun t => f t)‖ < δ := by
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (edge_span hf hr a ha) δ hδ
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  refine ⟨c,?_⟩
  have he : shortSum c (fun t => f t) = w := hc
  rwa [he,← dist_eq_norm]

#print axioms XuGap.edge_span
#print axioms XuGap.finite_short_shifts

end XuGap
