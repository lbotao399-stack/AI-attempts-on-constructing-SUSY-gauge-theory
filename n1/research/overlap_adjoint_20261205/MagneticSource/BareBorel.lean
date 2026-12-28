import BareClosed

/-!
# Measurability with no choice of a continuous rank or orientation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000

theorem measured_ket {A : α → Entries n} (e : Measurable A)
    (t : α → State n) (a : ∀ z, ∃ k, ∃ y : Roster (LinearMap.range (onArray (A z))) k,
      t z = y.ket) {F : State n → ℝ} (h : Continuous F) :
    Measurable (fun z => F (t z)) := by
  apply measurable_of_isClosed
  intro S s
  have q : (fun z => F (t z)) ⁻¹' S = A ⁻¹' (⋃ k, observed k F S) := by
    ext z
    obtain ⟨m,y,p⟩ := a z
    simp only [Set.mem_preimage,Set.mem_iUnion,observed_iff,p]
    constructor
    · exact fun c => ⟨m,y,c⟩
    rintro ⟨k,b,c⟩
    rwa [roster_unique y b] at c
  rw [q]
  exact e (MeasurableSet.iUnion fun k => observed_borel _ h s)

theorem borel_sum {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] (f : ℕ → α → E) (h : ∀ j, Measurable (f j)) :
    Measurable (fun z => ∑' j, f j z) := by
  classical
  let V := {z | Summable (fun j => f j z)}
  have m (s : Finset ℕ) : Measurable (fun z => ∑ j ∈ s, f j z) :=
    Finset.measurable_sum _ fun j _ => h j
  have b : MeasurableSet V := measurableSet_exists_tendsto (l:=atTop) m
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (fun s => (m s).indicator b)
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases q : z ∈ V
  · simp only [Set.indicator_of_mem q]
    exact (show Summable (fun j => f j z) from q).hasSum
  · simp only [Set.indicator_of_not_mem q,
      tsum_eq_zero_of_not_summable (show ¬ Summable (fun j => f j z) from q)]
    exact tendsto_const_nhds

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.measured_ket
#print axioms XuGap.MagneticGrid.borel_sum
