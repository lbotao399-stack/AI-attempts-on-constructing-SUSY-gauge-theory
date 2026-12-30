import PairPartition

/-! The original total four-slot column, with all pairs of sites and colors and the two source factors. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure)
variable {n m : ℕ} {A V : Config n}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {S : MagneticScales}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable (L : Micro S)
def total : Column L where
  test U := L.mass^2 * ∑ i : RootColor L.side, ∑ j : RootColor L.side, (pairCell L i j).test U
  scale := L.mass^2 * ∑ _i : RootColor L.side, ∑ _j : RootColor L.side, (1:ℝ)
  meas := measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
    Finset.measurable_sum _ (fun j _ => (pairCell L i j).meas)))
  bound U := ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => ((pairCell L i j).bound U).1))),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => ((pairCell L i j).bound U).2))) (sq_nonneg _)⟩

theorem total_integral : (total L).integral = L.mass^2 * fourIntegral L := by
  rw [fourIntegral,←integrate_cells,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  simp only [Column.density,total,one_mul]
  rw [mul_left_comm,Finset.mul_sum]
  simp only [Finset.mul_sum]

theorem total_mass (e : Even L.side) :
    (normalizedMass L 1 1).re = (total L).integral / L.vac.integral := by
  rw [source_one e,total_integral,Complex.ofReal_re]

#print axioms XuGap.MagneticGrid.Recovered.total
#print axioms XuGap.MagneticGrid.Recovered.total_integral
#print axioms XuGap.MagneticGrid.Recovered.total_mass

end XuGap.MagneticGrid.Recovered
end
