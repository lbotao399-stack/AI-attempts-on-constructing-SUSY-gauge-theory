import Recovered.Away

/-! Use the actual marked coincidences and the original vacuum divisor at every cutoff. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure)
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance


def amount (L : Micro S) : C(PairBox,ℝ) →ₗ[ℝ] ℝ :=
  (L.mass^2 / L.vac.integral) • cellEval L

theorem amount_eq (L : Micro S) (h : C(PairBox,ℝ)) :
    amount L h = L.mass^2 * cellEval L h / L.vac.integral :=
  div_mul_eq_mul_div _ _ _

theorem amount_pos (L : Micro S) (a : 0 ≤ h) : 0 ≤ amount L h :=
  mul_nonneg (div_nonneg (sq_nonneg _) (vac_nonneg _)) (cell_nonneg _ a)

theorem amount_order (L : Micro S) (u : h ≤ w) : amount L h ≤ amount L w := by
  have v := amount_pos L (sub_nonneg.mpr u)
  rwa [map_sub,sub_nonneg] at v

theorem amount_symm (L : Micro S) (h : C(PairBox,ℝ)) :
    amount L (flipPair h) = amount L h :=
  congrArg (L.mass^2 / L.vac.integral * ·) (cell_symmetric_test L h)

theorem amount_pair (e : Even L.side) (a : Continuous f) (b : Continuous g) :
    normalizedMass L f g = (amount L (pairedTest a b):ℂ) := by
  rw [paired_read e a b,amount_eq]

def weighed (L : Micro S) (a : 0 ≤ w) : Column L where
  test U := L.mass^2 * ∑ i : RootColor L.side, ∑ j : RootColor L.side,
    w (location i,location j) * (pairCell L i j).test U
  scale := L.mass^2 * ∑ i : RootColor L.side, ∑ j : RootColor L.side,
    w (location i,location j) * (pairCell L i j).scale
  meas := measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
    Finset.measurable_sum _ (fun j _ => measurable_const.mul (pairCell L i j).meas)))
  bound U := ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => mul_nonneg (a _) ((pairCell L i j).bound U).1))),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => mul_le_mul_of_nonneg_left ((pairCell L i j).bound U).2 (a _)))) (sq_nonneg _)⟩

theorem weighed_amount (L : Micro S) (a : 0 ≤ w) :
    (weighed L a).integral / L.vac.integral = amount L w := by
  rw [amount_eq]
  congr 1
  change _ = L.mass^2 * cellSum L (fun i j => w (location i,location j))
  rw [←integrate_cells,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  simp only [Column.density,weighed]
  rw [mul_left_comm,Finset.mul_sum]
  simp only [Finset.mul_sum,mul_left_comm (twistedGauge L.β U)]

#print axioms XuGap.MagneticGrid.Recovered.amount
#print axioms XuGap.MagneticGrid.Recovered.amount_eq
#print axioms XuGap.MagneticGrid.Recovered.amount_pos
#print axioms XuGap.MagneticGrid.Recovered.amount_order
#print axioms XuGap.MagneticGrid.Recovered.amount_symm
#print axioms XuGap.MagneticGrid.Recovered.amount_pair
#print axioms XuGap.MagneticGrid.Recovered.weighed
#print axioms XuGap.MagneticGrid.Recovered.weighed_amount

end XuGap.MagneticGrid.Recovered
end
