import Su2Weighted.Cycles
import Su2Mass.VacuumProduct

/-! Reality of the lifted Majorana form. Its averaging correction uses the transported real rectangular matrix and the same spin involution on both sides. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem average_fixed (U : Config (n*3)) (i : Slot n) (j : Slot (n*3)) :
    conj (average U i j) = (slotSwap n).coeff i * (slotSwap (n*3)).coeff j *
      average U ((slotSwap n).flip i) ((slotSwap (n*3)).flip j) := by
  simp only [average_entry,slotSwap,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    spinSwap.flip.injective.eq_iff]
  split
  next h => simp [h.2,spinSwap.square,map_ofNat]
  simp

theorem gram_fixed (U : Config (n*3)) :
    (slotSwap (n*3)).fixed ((average U)ᴴ * average U) := by
  rw [average_transpose]
  intro i j
  rw [Matrix.mul_apply,map_sum,Matrix.mul_apply,← Equiv.sum_comp (slotSwap n).flip,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.transpose_apply,map_mul,average_fixed,SpinSwap.twice,SpinSwap.opposite]
  have he := (slotSwap n).square k
  linear_combination
    (slotSwap (n*3)).coeff i * (slotSwap (n*3)).coeff j *
    average U k ((slotSwap (n*3)).flip i) *
    average U k ((slotSwap (n*3)).flip j) * he

variable [NeZero n] {β : ℝ} {U : Config n}

theorem charge_fixed (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    (slotSwap n).fixed charge := by
  have hc := bg_fixed_majorana β U 1 (as_background h)
  simpa [majoranaMatrix,massive] using hc

theorem lifted_fixed {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :
    (slotSwap (n*3)).fixed (charge * lifted U m) := by
  rw [Fine.lifted,mul_add]
  exact (slotSwap _).fixed_sum (bg_fixed_majorana β U m (as_background h))
    ((slotSwap _).fixed_prod (charge_fixed h) (gram_fixed U))

end XuGap.Su2Construction.Scalar
end
