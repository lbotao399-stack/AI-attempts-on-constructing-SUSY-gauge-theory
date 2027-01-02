import TargetThinRank.Experiment

/-! Operator norm convergence uses only the original separated word limits. The row arity need not be bounded over all tests. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem limit_response [FiniteDimensional ℂ E] (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (T : Experiment X.R E) :
    Tendsto (fun k => response T (readout X c β φ ψ k)) stages (𝓝 (response T W₀)) := by
  unfold response
  apply tendsto_finsetSum
  intro j _
  exact (subtract hS hW grow T.clean (T.legal j)).smul tendsto_const_nhds

end
end TargetThinRank

#print axioms TargetThinRank.limit_response
