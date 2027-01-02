import TargetThinRank.Reverse

/-! A finite linear combination and a separated spectator. Test labels and supports can vary across the index set. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

structure Experiment (R E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  length : ℕ
  rows : Fin length → SumOf R
  coeff : E →ₗ[ℂ] (Fin length → ℂ)
  spectator : Word R
  clean : Disjoined spectator
  legal : ∀ j, ∀ t ∈ rows j, Disjoined (t.2 ++ spectator)

variable {R : Type} (T : Experiment R E)

def row (x : E) : SumOf R := combination (T.coeff x) T.rows

def response [FiniteDimensional ℂ E] (W : Word R → ℂ) : E →L[ℂ] ℂ :=
  ∑ j, connected W (T.rows j) T.spectator •
    ((LinearMap.proj j).comp T.coeff).toContinuousLinearMap

theorem response_apply [FiniteDimensional ℂ E] (W : Word R → ℂ) (x : E) :
    response T W x = connected W (row T x) T.spectator := by
  rw [row,TargetThinNull.linear,response,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end
end TargetThinRank

#print axioms TargetThinRank.Experiment
#print axioms TargetThinRank.row
#print axioms TargetThinRank.response
#print axioms TargetThinRank.response_apply
