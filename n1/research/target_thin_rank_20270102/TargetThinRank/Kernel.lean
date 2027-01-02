import TargetThinNull.Equivalent

/-! Connected measurements can be indexed by an arbitrary set, including an empty one. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

def common (F : I → E →L[ℂ] ℂ) : Submodule ℂ E :=
  ⨅ i, LinearMap.ker (F i).toLinearMap

def screen (F : I → E →L[ℂ] ℂ) (s : Finset I) : Submodule ℂ E :=
  ⨅ i ∈ s, LinearMap.ker (F i).toLinearMap

theorem mem_common {x : E} : x ∈ common F ↔ ∀ i, F i x = 0 := by
  simp [common,Submodule.mem_iInf]

theorem mem_screen {s : Finset I} {x : E} :
    x ∈ screen F s ↔ ∀ i ∈ s, F i x = 0 := by
  simp [screen,Submodule.mem_iInf]

theorem complete_le (F : I → E →L[ℂ] ℂ) (s : Finset I) :
    common F ≤ screen F s := fun _ x => mem_screen.mpr fun i _ => mem_common.mp x i

end
end TargetThinRank

#print axioms TargetThinRank.common
#print axioms TargetThinRank.screen
#print axioms TargetThinRank.mem_common
#print axioms TargetThinRank.mem_screen
#print axioms TargetThinRank.complete_le
