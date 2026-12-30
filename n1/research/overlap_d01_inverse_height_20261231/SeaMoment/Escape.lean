import SeaMoment.Mismatch

/-! A fixed middle-band witness excludes a common-divisor comparison above the vacuum scale. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

theorem expense_floor (n : ℕ) (t : ℝ) :
    3 / 175 * ((n:ℝ)^4 * t^2) ≤ floorCost n 0 t := by
  have f : (4:ℝ)/25 ≤ SeaHopping.rate n := by unfold SeaHopping.rate; split <;> norm_num
  rw [floorCost,slots_count]
  linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (n:ℝ)^4 * t^2)]

include ht hu in
theorem fixed_witness :
    Real.exp (3/175 * ((r.geometry.n:ℝ)^4 * t^2)) * (71/12800) -
      SeaRatio.ceiling/2 ≤ liftCost r p i l a b ht hu (bestGate a b middle) := by
  apply le_trans _ (middle_obstruction r p i l a b ht hu)
  have h := Real.exp_le_exp.mpr (expense_floor r.geometry.n t)
  have k : (71:ℝ)/12800 ≤ retained r.geometry.n / 16 := by unfold retained; split <;> norm_num
  linarith only [mul_le_mul h k (by norm_num) (Real.exp_pos _).le]

theorem diverges (R : ℕ → FixedRegulator) (P : ∀ j, Site (R j).geometry.n)
    (T : ℕ → ℝ) (hT : ∀ j, 0 < T j) (hU : ∀ j, T j ≤ 1)
    (far : Tendsto (fun j => ((R j).geometry.n:ℝ)^4 * (T j)^2) atTop atTop) :
    Tendsto (fun j => liftCost (R j) (P j) i l a b (hT j) (hU j) (bestGate a b middle))
      atTop atTop := by
  have f := Real.tendsto_exp_atTop.comp
    (far.const_mul_atTop (show (0:ℝ) < 3/175 by norm_num))
  have g := (f.atTop_mul_const (show (0:ℝ) < 71/12800 by norm_num))
  apply tendsto_atTop.2
  intro z
  filter_upwards [g.eventually (eventually_ge_atTop (z+SeaRatio.ceiling/2))] with j hj
  exact (le_sub_iff_add_le.mpr hj).trans
    (fixed_witness (R j) (P j) i l a b (hT j) (hU j))

#print axioms XuGap.SeaMoment.expense_floor
#print axioms XuGap.SeaMoment.fixed_witness
#print axioms XuGap.SeaMoment.diverges

end XuGap.SeaMoment
