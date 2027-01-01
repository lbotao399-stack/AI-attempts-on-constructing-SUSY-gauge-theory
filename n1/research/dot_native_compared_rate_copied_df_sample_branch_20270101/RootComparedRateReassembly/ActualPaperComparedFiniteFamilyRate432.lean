import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The precise finite-family quantifier order for the original Compared
estimate: natural t→∞, at fixed t all sufficiently large cutoffs n,
uniformly over every admissible mirror at that cutoff and every pair.
This is the rate-reassembly lemma only, not a physical comparison. -/
namespace Paper
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actualPaperComparedFiniteFamilyRate432
    {I:Type*}[Fintype I](Θ:ℕ→Type*)(good:∀n,Θ n→Prop)
    (x:ℕ→I→ℂ)(y:∀t n:ℕ,Θ n→I→ℂ)(r:I→ℕ→ℝ)
    (hLim:∀p,Tendsto (r p) atTop (𝓝 0))
    (hBound:∀p t,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t):
    ∃ R:ℕ→ℝ,Tendsto R atTop (𝓝 0) ∧
      ∀t,∀ᶠ n in atTop,∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤R t:=by
  classical
  refine ⟨fun t=>∑ p:I,|r p t|,?_,?_⟩
  · have h:∀p:I,Tendsto (fun t=>|r p t|) atTop (𝓝 (0:ℝ)):=by
      intro p
      simpa [Real.norm_eq_abs] using (hLim p).norm
    simpa using (tendsto_finsetSum (s:=Finset.univ) (fun p _=>h p))
  · intro t
    have hh:∀ᶠ n in atTop,∀p,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t:=
      eventually_all.2 fun p=>hBound p t
    filter_upwards [hh] with n hn
    intro θ hθ p
    exact (hn p θ hθ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun p:I=>|r p t|) (fun q _=>abs_nonneg _) (Finset.mem_univ p)))

end
end Paper
#print axioms Paper.actualPaperComparedFiniteFamilyRate432
