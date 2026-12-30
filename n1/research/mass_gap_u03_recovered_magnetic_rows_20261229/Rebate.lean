import Recovered.Reserve

/-! Keep each summand including its original coefficient and multiplicity. -/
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

theorem split_weight (D : Reserve P c) (x y : T.X) (l : List T.M) :
    weight c (P.sites.symm x) (P.sites.symm y) *
      rootedWeight D.rate (completeRadius D.d T.ρ x y l) ≤
    rootedWeight a (completeRadius T.d T.ρ x y l) := by
  have w : 0 ≤ (l.map (T.ρ x)).sum := by
    apply List.sum_nonneg
    intro r h
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
    exact T.ρ_nonneg x m
  have z := D.cost x y
  unfold distance at z
  rw [weight,torusWeight,rootedWeight,rootedWeight,mul_left_comm,
    ← Real.exp_add,completeRadius,completeRadius]
  refine mul_le_mul (by linarith only [D.short x y]) (Real.exp_le_exp.mpr ?_)
    (Real.exp_nonneg _) (by linarith only [w,T.d_nonneg x y])
  linarith only [z,mul_le_mul_of_nonneg_right D.le w]

theorem split_cost (D : Reserve P c) (x y : T.X) (l : T.L) :
    weight c (P.sites.symm x) (P.sites.symm y) * cost T.F D.d T.ρ D.rate x y l ≤
      cost T.F T.d T.ρ a x y l := by
  rw [cost,cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (split_weight D x y _) (norm_nonneg _)

theorem split_sum (D : Reserve P c) (x y : T.X) :
    Summable (cost T.F D.d T.ρ D.rate x y) ∧
    weight c (P.sites.symm x) (P.sites.symm y) * (∑' l, cost T.F D.d T.ρ D.rate x y l) ≤
      ∑' l, cost T.F T.d T.ρ a x y l := by
  have u : Summable (cost T.F D.d T.ρ D.rate x y) := by
    have p (l : T.L) : 0 ≤ cost T.F D.d T.ρ D.rate x y l :=
      mul_nonneg (rootedWeight_nonneg _ _
        (completeRadius_nonneg _ _ D.hd T.ρ_nonneg x y _)) (norm_nonneg _)
    exact Summable.of_nonneg_of_le p
      (fun l => (le_mul_of_one_le_left (p l) (weight_one D.hc _ _)).trans (split_cost D x y l))
      (T.hsum x y)
  refine ⟨u,?_⟩
  rw [← tsum_mul_left]
  exact (u.mul_left _).tsum_le_tsum (split_cost D x y) (T.hsum x y)

#print axioms XuGap.MagneticGrid.Recovered.split_weight
#print axioms XuGap.MagneticGrid.Recovered.split_cost
#print axioms XuGap.MagneticGrid.Recovered.split_sum

end XuGap.MagneticGrid.Recovered
end
