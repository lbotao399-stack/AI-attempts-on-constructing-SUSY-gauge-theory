import SeaRecords.Finite

/-! Observable labels of the canonical finite partitions give the same sigma algebras as the successive finite reports. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
open MeasurableSpace ProbabilityTheory

variable {X Y : Type*} {m₀ : MeasurableSpace X} [mY : MeasurableSpace Y] [CountablyGenerated Y]

def label (n : ℕ) (y : Y) : countablePartition Y n :=
  ⟨countablePartitionSet n y,countablePartitionSet_mem n y⟩

theorem partition_information (Y : Type*) [MeasurableSpace Y] [CountablyGenerated Y] (n : ℕ) :
    information (label (Y:=Y) n) = countableFiltration Y n := by
  apply le_antisymm
  · exact (measurable_countablePartitionSet_subtype n ⊤).comap_le
  · refine generateFrom_le fun t ht => ?_
    refine ⟨{⟨t,ht⟩},trivial,?_⟩
    ext y
    change label n y = ⟨t,ht⟩ ↔ _
    rw [Subtype.ext_iff]
    exact countablePartitionSet_eq_iff y ht

theorem label_information {R : X → Y} (hr : Measurable[m₀] R) (n : ℕ) :
    information (label n ∘ R) = bins hr n := by
  change _ = MeasurableSpace.comap R (countableFiltration Y n)
  rw [← partition_information,information,information,MeasurableSpace.comap_comp]

variable {s : ActualU1ResidualStage} {f w : Family s} {A B : ℝ}

def finite_read (s : ActualU1ResidualStage) (f w : Family s)
    (R : Field s × ℝ → Y) (n : ℕ) : ℝ :=
  letI := Fintype.ofFinite (countablePartition Y n)
  ∑ i : countablePartition Y n, ‖value s f w (select (label n ∘ R) i)‖

theorem finite_is_best (hs : 0 < s.rho) (hf : Controlled s f A) (hw : Controlled s w B)
    {R : Field s × ℝ → Y} (hr : Measurable R) (n : ℕ) :
    finite_read s f w R n = best s f w (bins hr n) := by
  letI := Fintype.ofFinite (countablePartition Y n)
  have h : information (label n ∘ R) ≤ full s := (label_information hr n).le.trans ((bins hr).le n)
  rw [← label_information hr n,sum_after_integral hs hf hw h]
  rfl

#print axioms XuGap.SeaRecords.label
#print axioms XuGap.SeaRecords.partition_information
#print axioms XuGap.SeaRecords.label_information
#print axioms XuGap.SeaRecords.finite_read
#print axioms XuGap.SeaRecords.finite_is_best

end XuGap.SeaRecords
