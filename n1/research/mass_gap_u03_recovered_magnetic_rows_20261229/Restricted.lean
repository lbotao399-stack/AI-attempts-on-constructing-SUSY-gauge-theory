import Recovered.Rebate

/-! Re-use the block estimate at the remaining mark radius. No coefficient is altered. -/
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

def residual (D : Reserve P c) : RootedRoster k D.rate where
  X := T.X
  M := T.M
  L := T.L
  finite := T.finite
  nonempty := T.nonempty
  F := T.F
  d := D.d
  d_nonneg := D.hd
  ρ := T.ρ
  ρ_nonneg := T.ρ_nonneg
  hsum := fun x y => (split_sum D x y).1

def reducedBlock (D : Reserve P c) : BlockMap (residual D) n where
  sites := P.sites
  mark := P.mark
  lengths := D.wind
  block := P.block
  left := P.left
  right := P.right
  same := P.same
  unitL := P.unitL
  unitR := P.unitR

theorem split_site (D : Reserve P c) (x y : Site n) :
    weight c x y * (∑' l, cost T.F D.d T.ρ D.rate (P.sites x) (P.sites y) l) ≤
      ∑' l, cost T.F T.d T.ρ a (P.sites x) (P.sites y) l := by
  simpa only [Equiv.symm_apply_apply] using (split_sum D (P.sites x) (P.sites y)).2

theorem pay_site (D : Reserve P c) (x y : Site n) (f : PhysicalSpin → ℂ)
    (h : (∑ i, ‖f i‖) ≤
      (∑' l, cost T.F D.d T.ρ D.rate (P.sites x) (P.sites y) l) * unitPrice s n) :
    (∑ i, weight c x y * ‖f i‖) ≤
      (∑' l, cost T.F T.d T.ρ a (P.sites x) (P.sites y) l) * unitPrice s n := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h (zero_le_one.trans (weight_one D.hc x y))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (split_site D x y) (price_nonneg _ _)

#print axioms XuGap.MagneticGrid.Recovered.residual
#print axioms XuGap.MagneticGrid.Recovered.reducedBlock
#print axioms XuGap.MagneticGrid.Recovered.split_site
#print axioms XuGap.MagneticGrid.Recovered.pay_site

end XuGap.MagneticGrid.Recovered
end
