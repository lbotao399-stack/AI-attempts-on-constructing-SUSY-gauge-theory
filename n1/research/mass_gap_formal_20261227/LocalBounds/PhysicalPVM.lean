import LocalBounds.PositiveChart
import LocalBounds.PhysicalProjection

/-!
# Intrinsic projection-valued measure from the physical translations

For this statement positive energy suffices. We need no spin action
or supercharges. Countable additivity holds in the strong topology.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

theorem Compose.physical_pvm (g : Generators m)
    (positive : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re) :
    (∀ v, translationLaw m v (physicalMeasure m v)) ∧
    (∀ v K, MeasurableSet K → physicalMeasure m v K =
      ENNReal.ofReal (‖physicalProj m K v‖^2)) ∧
    physicalProj m univ = 1 ∧
    (∀ K, MeasurableSet K → star (physicalProj m K) = physicalProj m K ∧
      ‖physicalProj m K‖ ≤ 1 ∧ ∀ x, Commute (physicalProj m K) (m.U x)) ∧
    (∀ K L, MeasurableSet K → MeasurableSet L →
      physicalProj m K * physicalProj m L = physicalProj m (K ∩ L)) ∧
    (∀ K : ℕ → Set Four, (∀ i, MeasurableSet (K i)) →
      Pairwise (fun i j => Disjoint (K i) (K j)) →
      ∀ v, Tendsto (fun n => ∑ i ∈ Finset.range n, physicalProj m (K i) v)
        atTop (𝓝 (physicalProj m (⋃ i, K i) v))) := by
  obtain ⟨X,ms,η,S,action⟩ := translation_model g positive
  rw [physical_measure action]
  refine ⟨model_law action,?_,?_,fun K hK => ⟨physical_proj_star action hK,
    physical_proj_contract action hK,physical_proj_translations action hK⟩,?_,?_⟩
  · intro v K hK
    rw [physical_projection action hK,S.mass v hK]
  · rw [physical_projection action MeasurableSet.univ]
    exact ContinuousLinearMap.ext S.proj_univ
  · intro K L hK hL
    rw [physical_projection action hK,physical_projection action hL,
      physical_projection action (hK.inter hL)]
    exact ContinuousLinearMap.ext (S.inter hK hL)
  · intro K hK hd v
    have h : ∀ i, physicalProj m (K i) = S.proj (K i) :=
      fun i => physical_projection action (hK i)
    simp only [h, physical_projection action (MeasurableSet.iUnion hK)]
    exact S.countable K hK hd v

#print axioms XuGap.Compose.physical_pvm
end XuGap
