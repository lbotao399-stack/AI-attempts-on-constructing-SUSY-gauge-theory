import Recovered.PricedSum
import Recovered.Recorded

/-! Both original matrices satisfy the full exponential Schur bound at their true degree. -/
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
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualNativeQuaternionicMatrix
variable {K J : Op n} {N : ℕ} {π₀ : Caps} {H : Tower N π₀}
variable {W C : ℝ} {p : PatchChoice}
variable {Z : Couple H n} {ε : ℝ}
open XuGap.ActualMagneticGraphProjector
variable {u : ℝ}

theorem powered (d : small A u) (e : Controls P c u) :
    P.family.absRead (sample A P.mark) ∧
    bounds (P.read A) c (T.mass * (fibrePrice * u^k)) := by
  letI := T.finite
  have b := roster_budget T
  have ht := mul_nonneg fibre_pos.le (pow_nonneg d.1 k)
  refine ⟨fun i j => (priced_row d e i j.1).1 j.2, reflect_bounds ?_ ?_⟩
  · intro i
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun y _ => (priced_row d e i y).2)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((P.sites.sum_comp (fun y => ∑' l, cost T.F T.d T.ρ a (P.sites i.1) y l)).trans_le
        (b.2.1 _)) ht
  · intro j
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun x _ => priced_col d e x j)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((P.sites.sum_comp (fun x => ∑' l, cost T.F T.d T.ρ a x (P.sites j.1) l)).trans_le
        (b.2.2 _)) ht

def sharpCost (π₀ : Caps) (u : ℝ) :=
  π₀.first * (fibrePrice*u) + π₀.second * (fibrePrice*u^2)

theorem full_cost (d : small A u) (e : Controls Z.one c u) (f : Controls Z.two c u) :
    absolute Z A ∧ bounds (Z.read A) c (sharpCost π₀ u) ∧
    bounds (Z.two.read A) c (π₀.second * (fibrePrice*u^2)) := by
  obtain ⟨a,h⟩ := powered d e
  obtain ⟨b,g⟩ := powered d f
  rw [pow_one] at h
  have h₀ := weighted_raise h (mul_le_mul_of_nonneg_right (recovered H).1
    (mul_nonneg fibre_pos.le d.1))
  have g₀ := weighted_raise g (mul_le_mul_of_nonneg_right (recovered H).2.1
    (mul_nonneg fibre_pos.le (sq_nonneg _)))
  exact ⟨⟨a,b⟩,weighted_add e.hc h₀ g₀,g₀⟩

#print axioms XuGap.MagneticGrid.Recovered.powered
#print axioms XuGap.MagneticGrid.Recovered.sharpCost
#print axioms XuGap.MagneticGrid.Recovered.full_cost

end XuGap.MagneticGrid.Recovered
end
