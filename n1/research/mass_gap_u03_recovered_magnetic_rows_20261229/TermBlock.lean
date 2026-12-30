import Recovered.Term
import Recovered.Weighted

/-! True first and second powers in the same weighted physical matrix norm. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {P : BlockMap T n}

open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativeTorusWeight (torusWeight torusWeight_ge torusNatDist torusShift
  torusNatDist_le indexNatLength)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
variable {c : ℝ}
variable {u : ℝ}

structure Controls (P : BlockMap T n) (c u : ℝ) : Prop where
  lengths : intrinsicLengths T P.mark
  dist : span P
  ha : 0 ≤ a
  hc : 0 ≤ c
  rate : 4*c ≤ a
  degree : k = 1 ∨ k = 2
  cover : coversTwo n a u

theorem displacement (e : Controls P c u) (x y : Site n) :
    c*distance x y ≤ a*T.d (P.sites x) (P.sites y) := by
  linarith only [mul_le_mul_of_nonneg_left (e.dist x y) e.hc,
    mul_le_mul_of_nonneg_right e.rate (T.d_nonneg (P.sites x) (P.sites y))]

theorem charged_block (d : small A u) (e : Controls P c u) (x y : Site n) (l : T.L) :
    weight c x y * (fibrePrice * ‖P.value (P.sites x) (P.sites y) l‖ *
      ‖((T.F.marks (P.sites x) (P.sites y) l).map (sample A P.mark)).prod‖) ≤
      cost T.F T.d T.ρ a (P.sites x) (P.sites y) l * (fibrePrice * u^k) := by
  have f := power_term d e.ha e.cover e.lengths e.degree _ _ l (displacement e x y)
  have v := (transported _ _ _ (P.unitL (P.sites x) (P.sites y) l)
    (P.unitR (P.sites x) (P.sites y) l)).trans_eq (P.same (P.sites x) (P.sites y) l)
  have p := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (Real.exp_nonneg (c*distance x y))) (norm_nonneg
      ((T.F.marks (P.sites x) (P.sites y) l).map (sample A P.mark)).prod)).trans f
  calc
    _ = fibrePrice * (Real.exp (c*distance x y) * ‖P.value (P.sites x) (P.sites y) l‖ *
      ‖((T.F.marks (P.sites x) (P.sites y) l).map (sample A P.mark)).prod‖) := by
      rw [show weight c x y = Real.exp (c*distance x y) from rfl]; ring
    _ ≤ _ := by
      rw [mul_left_comm (cost _ _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left p fibre_pos.le

#print axioms XuGap.MagneticGrid.Recovered.Controls
#print axioms XuGap.MagneticGrid.Recovered.displacement
#print axioms XuGap.MagneticGrid.Recovered.charged_block

end XuGap.MagneticGrid.Recovered
end
