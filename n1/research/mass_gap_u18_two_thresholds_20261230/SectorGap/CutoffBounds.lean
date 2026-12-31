import SectorGap.CutoffGrid
import SectorGap.StripFamily

/-!
# Uniformity from the order of the finite tests

For growth the deficit budget is one unit above the measured deficit.
For sign the budget is chosen once before the period and location.
The calibration floor is uniform in the tolerance.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.FiniteCell
open ZeroGrid EnergyGrid BareRunning.Schedule

variable {s : BareRunning.Schedule} {L : Listing s.drive}

theorem square_price (η H : ℝ) :
    price η (H+1)^2 = Real.exp η * Real.exp (η*H) := by
  rw [price,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem Samples.growth (t : Samples L) (rel : L.Relative)
    (l : L.Small 1) (w : TwistBound L.scalar.disk) :
    Bands.Growth (Reached L) s.cost := by
  obtain ⟨A,hA⟩ := first_energy L rel l w
  intro η hp
  obtain ⟨d,h⟩ := t η hp
  let B := ((4*d.cap+2)/d.floor)*Real.exp η
  refine ⟨max A B,fun i x H e u loc => ?_⟩
  have nonneg : 0 ≤ H := by
    obtain ⟨hx,c,hc,r,f⟩ := u
    simpa using ChargeCalibration.deficit_floor (Calibrated.upper L) (Ioo_subset_Icc_self hx) f
  by_cases z : i = 0
  · subst i
    have cost := (hA _ _ _ u).trans (le_max_left A B)
    exact cost.trans (le_mul_of_one_le_right ((abs_nonneg _).trans cost)
      (Real.one_le_exp (mul_nonneg hp.le nonneg)))
  have pos : 0 ≤ H+1 := by linarith
  obtain ⟨I,g⟩ := h _ pos 1 one_pos
  have pw : 1 ≤ price η (H+1) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hp.le pos) (by norm_num))
  have bound : |e| ≤ ((4*d.cap+2)/d.floor)*price η (H+1)^2 :=
    (g i (Nat.pos_of_ne_zero z)).pass rel u (loc.resolve_left z) (by linarith)
      continuous_abs (fun y N hy hr r => r.absolute pw (speed_one s hy i N) hr)
  rw [square_price,← mul_assoc] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (Real.exp_pos _).le)

theorem Samples.sign (t : Samples L) (rel : L.Relative) :
    Bands.Sign (Reached L) s.cost := by
  intro K ε he
  obtain ⟨d,h⟩ := t 1 one_pos
  let D := max 0 K + 1
  have v : 0 ≤ D := add_nonneg (le_max_left _ _) one_pos.le
  have wp : 0 < price 1 D := Real.exp_pos _
  let δ := ε*d.floor / (84774 * price 1 D)
  have hd : 0 < δ := div_pos (mul_pos he d.pos) (by positivity)
  obtain ⟨I,g⟩ := h D v δ hd
  filter_upwards [eventually_ge_atTop I,eventually_gt_atTop 0] with i hi pi
  intro x H e u loc low
  have mm : H < D := (low.trans (le_max_right 0 K)).trans_lt (lt_add_one _)
  have h₀ : -e ≤ 84774*δ*price 1 D/d.floor :=
    (g i pi).pass rel u loc mm continuous_neg
      (fun y N hy hr r => r.lower wp hd hi (speed_one s hy i N) hr)
  refine h₀.trans_eq ?_
  unfold δ
  have := d.pos
  field_simp
  ring

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.square_price
#print axioms SectorGap.FiniteCell.Samples.growth
#print axioms SectorGap.FiniteCell.Samples.sign
