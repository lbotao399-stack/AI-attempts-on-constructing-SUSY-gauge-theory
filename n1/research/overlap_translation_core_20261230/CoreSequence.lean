import CoreSeqClaim
import CoreLift
import CoreDiag
import CoreEnergy

/-!
# One local sequence works in every momentum and energy graph
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

theorem sequence : SequenceClaim := by
  intro H _ _ _ U W s d v
  obtain ⟨u,w,e⟩ := diagonal U W s d v
  refine ⟨u,w,fun A h => ?_⟩
  have a := lift_zero U A h (fun n => v-u n) e []
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  simpa only [monomial,List.map_nil,List.prod_nil,Module.End.one_apply] using a

theorem energy_sequence (h : Translations T) (d : Total T.U T.localVectors)
    (v : T.U.smooth) :
    ∃ u : ℕ → T.U.smooth, (∀ n, u n ∈ T.localVectors) ∧
      ∀ k, Tendsto (fun n => ‖(T.U.energy k (v-u n) : T.H)‖) atTop (𝓝 0) := by
  obtain ⟨u,w,e⟩ := sequence T.U T.localVectors (stable h) d v
  exact ⟨u,w,fun k => e _ (energy_mem _ k)⟩

#print axioms LocalCore.sequence
#print axioms LocalCore.energy_sequence
end LocalCore
