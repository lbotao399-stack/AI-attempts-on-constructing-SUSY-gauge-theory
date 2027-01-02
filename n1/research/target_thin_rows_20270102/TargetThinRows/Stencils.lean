import TargetThinRows.Tower
import TargetThinRows.MeasuredLower
import TargetThinRank.Components

/-! Measure only the original stencils and finitely many raw rows. A probe need not be bounded on the space of all polymer arrays. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {J Ω : Type} [Fintype J] {b : Module.Basis J ℂ E} {B : ℝ}
    {l : Filter Ω} {S : Ω → Tower E ν}

def stencilCost (b : Module.Basis J ℂ E) (B : ℝ) :=
  ∑ j, B * ‖(b.coord j).toContinuousLinearMap‖

theorem by_stencil (P : E →L[ℂ] ℂ) (h : ∀ j, ‖P (b j)‖ ≤ B) :
    ‖P‖ ≤ stencilCost b B := by
  conv_lhs => rw [TargetThinRank.resolution b P]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)

namespace Tower

abbrev Probe (S : Tower E ν) := S.space (S.last+1) →ₗ[ℂ] ℂ

def onColumn {S : Tower E ν} (u : S.Probe) : E →L[ℂ] ℂ :=
  (u.comp (S.chain.column (S.last+1))).toContinuousLinearMap

theorem probe_formula {S : Tower E ν} (u : S.Probe) (j : Fin ν) :
    onColumn u (S.ground j) =
      u (S.rows j) - u (S.chain.rem (S.last+1) (S.rows j)) := by
  change u (S.chain.column _ (S.ground j)) = _
  rw [Chain.rem,map_sub,sub_sub_cancel]
  rfl

end Tower

end
end TargetThinRows

#print axioms TargetThinRows.stencilCost
#print axioms TargetThinRows.by_stencil
#print axioms TargetThinRows.Tower.Probe
#print axioms TargetThinRows.Tower.onColumn
#print axioms TargetThinRows.Tower.probe_formula
