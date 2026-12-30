import VacuumTests.Raw
import VacuumTests.Chart

/-! The original faithful space has a canonical linear copy in the physical Hilbert space. The identification is independent of representatives. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable (Z : ContinuumSector J Λ ι) (K : ActualOperators8Labels Z.fields)
    (A : ActualFreeFZAnchors Z.fields) (L : ActualFreeLabelClosure Z.fields)
local notation "R" => actualFreeRawPointMultiplet Z.fields K A
local notation "C₀" => actualFaithfulChart Z K A L

def faithfulSpace : ActualFaithfulFieldSpace Z.fields K A ≃ₗ[ℂ] LinearMap.range (state Z) :=
  (Submodule.quotEquivOfEq _ _ (raw_kernel Z K A).symm).trans (state Z).quotKerEquivRange

theorem faithful_mk (c : ι →₀ ℂ) :
    (faithfulSpace Z K A ((R).null.mkQ c) : H) = state Z c :=
  rfl

theorem faithful_state (x : ActualFaithfulFieldSpace Z.fields K A) :
    chartState (C₀) x = (faithfulSpace Z K A x : H) := by
  obtain ⟨c,rfl⟩ := (R).null.mkQ_surjective x
  rw [faithful_mk,chart_eq]
  exact faithful_row Z K A L c

theorem faithful_injective : Function.Injective (chartState (C₀)) := by
  intro x y h
  apply (faithfulSpace Z K A).injective
  apply Subtype.ext
  rwa [← faithful_state Z K A L,← faithful_state Z K A L]

theorem faithful_range :
    LinearMap.range (chartState (C₀)) = LinearMap.range (state Z) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    rw [faithful_state]
    exact Subtype.property _
  intro h
  obtain ⟨v,e⟩ := (faithfulSpace Z K A).surjective ⟨x,h⟩
  exact ⟨v,(faithful_state Z K A L v).trans (congrArg Subtype.val e)⟩

#print axioms XuGap.VacuumTests.faithfulSpace
#print axioms XuGap.VacuumTests.faithful_mk
#print axioms XuGap.VacuumTests.faithful_state
#print axioms XuGap.VacuumTests.faithful_injective
#print axioms XuGap.VacuumTests.faithful_range

end XuGap.VacuumTests
