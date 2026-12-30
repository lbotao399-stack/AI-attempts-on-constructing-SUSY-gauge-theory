import SeaSpectator.Packet

/-! Countably many disjoint tests can be combined without a bound on the cardinality of the support. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {X : Type*} [MeasurableSpace X]
variable {S : X → Finset ℝ} {a : X → ℝ → ℂ}

open Set

def bit {Y : Type*} (E : Set Y) (p : Y) : ℂ := if p ∈ E then 1 else 0

theorem read_range {ι : Type*} {w : ι → X × ℝ → ℂ} (h : ∀ i, reads S a (w i))
    (I : Finset ι) : reads S a (fun p => ∑ i ∈ I, w i p) := by
  induction I using Finset.induction_on with
  | empty => simpa using read_zero S a
  | @insert b I hb ih =>
    simp only [Finset.sum_insert hb]
    exact read_sum (h b) ih

theorem bit_compl {Y : Type*} (E : Set Y) :
    bit Eᶜ = fun p => 1 - bit E p := by
  ext p
  by_cases h : p ∈ E <;> simp [bit,h]

theorem bit_limit {Y : Type*} (E : ℕ → Set Y) (hd : Pairwise (Function.onFun Disjoint E)) (p : Y) :
    Tendsto (fun j => ∑ i ∈ Finset.range j, bit (E i) p) atTop (𝓝 (bit (⋃ i, E i) p)) := by
  apply tendsto_nhds_of_eventually_eq
  by_cases h : p ∈ ⋃ i, E i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    filter_upwards [eventually_gt_atTop i] with j hj
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hj)]
    · simp [bit,hi,h]
    · intro k _ hk
      have hn : p ∉ E k := fun hp => Set.disjoint_left.mp (hd hk) hp hi
      simp [bit,hn]
  · have hn : ∀ i, p ∉ E i := fun i hi => h (mem_iUnion.mpr ⟨i,hi⟩)
    exact Eventually.of_forall (fun _ => by simp [bit,hn,h])

theorem read_disjoint (E : ℕ → Set (X × ℝ)) (hd : Pairwise (Function.onFun Disjoint E))
    (h : ∀ i, reads S a (bit (E i))) : reads S a (bit (⋃ i, E i)) :=
  read_limit (v:=fun j p => ∑ i ∈ Finset.range j, bit (E i) p)
    (fun j => read_range h (Finset.range j)) (fun x c _ _ => bit_limit E hd (x,c))

#print axioms XuGap.SeaSpectator.bit
#print axioms XuGap.SeaSpectator.read_range
#print axioms XuGap.SeaSpectator.bit_compl
#print axioms XuGap.SeaSpectator.bit_limit
#print axioms XuGap.SeaSpectator.read_disjoint

end XuGap.SeaSpectator
