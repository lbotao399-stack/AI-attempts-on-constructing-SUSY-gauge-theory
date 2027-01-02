import TargetReconstruction.Bounds.Compose
import TargetReconstruction.Bounds.Diagonal
import TargetReconstruction.Bounds.Support
import TargetReconstruction.Bounds.Array

/-! Native import replay PENDING. This is the exact cutoff-only subtheorem of
`TargetReconstruction.Bounds.limitsFromBounds_of`, restricted before the
infinite-period laws are invoked. It does not prove `RawArray.Bounded`. -/
namespace Paper.Step14FromActualBounds
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-- One strict common cutoff subsequence for the actual target raw array,
using only the actual fixed-period word bounds from the preceding physical step. -/
theorem cutoff_from_bounds (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hB : X.Bounded c β) :
    ∃ (φ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ), StrictMono φ ∧ X.CutoffLimit c β φ S := by
  obtain ⟨φ, S, hφ, h⟩ := Bounds.diagonalNode ℕ X.R (X.value c β)
    (fun m => Bounds.OnTorus (p m)) X.countable
    (fun m => Bounds.supportNode.1 _ (hp m)) (fun _ _ _ h => h.1)
    (fun m k K _ => .of_forall fun n => Bounds.arrayNode c p N β Z X hc hp m n k K)
    (fun m k K hK v g hg => hB m _ (Bounds.separate_word hK v hg))
  refine ⟨φ, S, hφ, ?_⟩
  intro m w hw
  simpa only [Bounds.word_get] using (h m _ _ (Bounds.onTorus_of_separate hw)).2
    (fun j => (w.get j).1) (fun j => (w.get j).2) fun j => subset_rfl

/-- The same strict subsequence retains every previously selected compensated scalar
limit. The actual scalar sequence must be supplied by the physical RG history. -/
theorem cutoff_preserves_scalar (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (D : ℕ → ℕ → ℂ) (Δ : ℕ → ℂ)
    (hD : ∀ m, Tendsto (D m) atTop (𝓝 (Δ m))) :
    ∀ m, Tendsto (fun n => D m (φ n)) atTop (𝓝 (Δ m)) :=
  fun m => (hD m).comp hφ.tendsto_atTop

end
end Paper.Step14FromActualBounds
#print axioms Paper.Step14FromActualBounds.cutoff_from_bounds
#print axioms Paper.Step14FromActualBounds.cutoff_preserves_scalar
