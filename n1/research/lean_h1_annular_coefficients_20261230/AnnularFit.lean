import D4Bridge.FluxSeries

/-!
# Finite coefficient fits before taking the radial limit
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    {P₀ : Separated I V} {s : ℕ → ℝ} {x y : ℕ → I → ℂ}

/-- One finite subspace across all sites, with a separate residual constant for each site. -/
def Fits (P₀ : Separated I V) (s : ℕ → ℝ) (x : ℕ → I → ℂ) : Prop :=
  ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → V),
    (∀ n, Y n ∈ E) ∧ ∀ i : I, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ‖x n i - P₀.eval i (Y n)‖ ≤ B * s n

/-- The finite labels and coefficient sequences of the original annular interface. -/
def Coefficients (P₀ : Separated I V) (s : ℕ → ℝ) (x : ℕ → I → ℂ) : Prop :=
  ∃ (N : ℕ) (label : Fin N → V) (c : ℕ → Fin N → ℂ),
    ∀ i : I, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ‖x n i - P₀.eval i (∑ j, c n j • label j)‖ ≤ B * s n

theorem from_coefficients (cfs : Coefficients P₀ s x) : Fits P₀ s x := by
  obtain ⟨N, label, c, b⟩ := cfs
  let E := Submodule.span ℂ (Set.range label)
  refine ⟨E, FiniteDimensional.span_of_finite ℂ (Set.finite_range label),
    fun n => ∑ j, c n j • label j, ?_, b⟩
  exact fun n => E.sum_mem fun j _ =>
    E.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))

theorem flux (a : Fits P₀ s x) (hs : Tendsto s atTop (𝓝 0)) :
    x ∈ fluxSeries P₀ 1 := by
  obtain ⟨E, fd, Y, mem, b⟩ := a
  refine ⟨E, fd, Y, mem, ?_⟩
  intro i
  obtain ⟨B, _, fit⟩ := b i
  have bd : Tendsto (fun n => B * s n) atTop (𝓝 0) := by simpa using hs.const_mul B
  exact squeeze_zero_norm' fit bd

#print axioms XuGap.AnnularTransfer.Fits
#print axioms XuGap.AnnularTransfer.Coefficients
#print axioms XuGap.AnnularTransfer.from_coefficients
#print axioms XuGap.AnnularTransfer.flux
end XuGap.AnnularTransfer
