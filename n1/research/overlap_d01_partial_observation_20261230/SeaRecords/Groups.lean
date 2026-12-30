import SeaRecords.Optimum

/-! A finite record stores a single complex charge per cell. The finite sum includes empty cells with coefficient zero. -/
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
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}
variable {Y : Type*} {r : X → Y}

def information (r : X → Y) := MeasurableSpace.comap r ⊤

theorem cell_meas (r : X → Y) (i : Y) :
    MeasurableSet[information r] {x | r x = i} :=
  ⟨{i},trivial,rfl⟩

theorem by_record (r : X → Y) (a : Y → ℂ) :
    Measurable[information r] (fun x => a (r x)) :=
  fun t _ => ⟨a ⁻¹' t,trivial,rfl⟩

theorem fiber_eq (hq : Measurable[information r] q) {x y : X} (e : r x = r y) : q x = q y := by
  obtain ⟨u,_,hu⟩ := hq (measurableSet_singleton (q y))
  change x ∈ q ⁻¹' {q y}
  rw [← hu,Set.mem_preimage,e]
  change y ∈ r ⁻¹' u
  rw [hu]
  rfl

theorem as_table (hq : Measurable[information r] q) (hb : ∀ x, ‖q x‖ ≤ 1) :
    ∃ a : Y → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧ q = fun x => a (r x) := by
  let a : Y → ℂ := fun i => if h : ∃ x, r x = i then q h.choose else 0
  refine ⟨a,fun i => ?_,?_⟩
  · dsimp only [a]
    split
    · exact hb _
    · simp
  · funext x
    have h : ∃ y, r y = r x := ⟨x,rfl⟩
    dsimp only [a]
    rw [dif_pos h]
    exact fiber_eq hq h.choose_spec.symm

def cell (μ : @Measure X m₀) (z : X → ℂ) (r : X → Y) (i : Y) : ℂ :=
  ∫ x in {x | r x = i}, z x ∂μ

variable [Fintype Y]

theorem regroup (hr : information r ≤ m₀) (hz : Integrable z μ) (a : Y → ℂ) :
    (∫ x, a (r x) * z x ∂μ) = ∑ i, a i * cell μ z r i := by
  let g (i : Y) := Set.indicator {x | r x = i} (fun x => a i * z x)
  have hem (i : Y) : MeasurableSet[m₀] {x | r x = i} := hr _ (cell_meas r i)
  have h : (fun x => a (r x) * z x) = fun x => ∑ i, g i x := by
    funext x
    simp [g,Set.indicator,Finset.sum_ite_eq]
  rw [h,integral_finset_sum (f:=g) Finset.univ (fun i _ => (hz.const_mul (a i)).indicator (hem i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell,← integral_const_mul]
  exact integral_indicator (hem i)

#print axioms XuGap.SeaRecords.information
#print axioms XuGap.SeaRecords.cell_meas
#print axioms XuGap.SeaRecords.by_record
#print axioms XuGap.SeaRecords.fiber_eq
#print axioms XuGap.SeaRecords.as_table
#print axioms XuGap.SeaRecords.cell
#print axioms XuGap.SeaRecords.regroup

end XuGap.SeaRecords
