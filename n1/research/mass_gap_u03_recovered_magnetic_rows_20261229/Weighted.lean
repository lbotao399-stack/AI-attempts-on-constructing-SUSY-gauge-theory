import Recovered.Restricted
import Recovered.Native

/-! Pass both weighted sums unchanged through the site and spin reflection. -/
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
variable {K : Op n}

def bounds (K : Op n) (c t : ℝ) : Prop :=
  rowBound (stationaryWeight n c) (pushMatrix K) t ∧
  colBound (stationaryWeight n c) (pushMatrix K) t

theorem reflect_bounds
    (w : rowBound (pullWeight (stationaryWeight n c)) K r)
    (v : colBound (pullWeight (stationaryWeight n c)) K r) :
    bounds K c r := by
  constructor
  · intro i
    obtain ⟨x,rfl⟩ := (nativeSlot n).surjective i
    rw [← Equiv.sum_comp (nativeSlot n)]
    simp only [push_norm,Equiv.symm_apply_apply]
    exact w x
  · intro j
    obtain ⟨y,rfl⟩ := (nativeSlot n).surjective j
    rw [← Equiv.sum_comp (nativeSlot n)]
    simp only [push_norm,Equiv.symm_apply_apply]
    exact v y

theorem weighted (D : Reserve P c)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    P.family.absRead (sample A P.mark) ∧ bounds (P.read A) c (T.mass * unitPrice s n) := by
  letI := T.finite
  have b := roster_budget T
  refine ⟨fun i j => (physical_row (reducedBlock D) q D.hr D.ready i j.1).1 j.2,
    reflect_bounds ?_ ?_⟩
  · intro i
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun y _ => pay_site D i.1 y (fun f => P.read A i (y,f))
      (physical_row (reducedBlock D) q D.hr D.ready i y).2)).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (price_nonneg _ _)
    exact (P.sites.sum_comp
      (fun y => ∑' l, cost T.F T.d T.ρ a (P.sites i.1) y l)).trans_le (b.2.1 _)
  · intro j
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun x _ => pay_site D x j.1 (fun f => P.read A (x,f) j)
      (physical_col (reducedBlock D) q D.hr D.ready x j))).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (price_nonneg _ _)
    exact (P.sites.sum_comp
      (fun x => ∑' l, cost T.F T.d T.ρ a x (P.sites j.1) l)).trans_le (b.2.2 _)

#print axioms XuGap.MagneticGrid.Recovered.bounds
#print axioms XuGap.MagneticGrid.Recovered.reflect_bounds
#print axioms XuGap.MagneticGrid.Recovered.weighted

end XuGap.MagneticGrid.Recovered
end
