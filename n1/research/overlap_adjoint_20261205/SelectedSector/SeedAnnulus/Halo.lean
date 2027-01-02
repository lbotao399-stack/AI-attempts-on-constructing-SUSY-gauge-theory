import SeedAnnulus.Site

/-! An annular query is outside every inner region, even when the candidate seed initially belongs to a different full component. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open SeedBudget NativeSchwartz ActualInnerOwnerRefinement851 ActualInnerUnionReserve851
  ActualCompulsoryOwnerFinal851 ActualSelectedEnergyRoster851 ActualOwnerEnergyExponential851
  ActualSeedOwnerCardinality851
variable {Y Seed : Type} [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed]
    {s : Seed → Finset Y} {r : ℝ} {o : originalFullSeedComponent851 s r} {x : Y}
    (inside : annulus s r o x = true)

include inside in
theorem near :
    ∃ i, originalFullSeedOwner851 s r i = o ∧ ∃ y ∈ s i, dist x y ≤ 200*r := by
  have h := (Bool.and_eq_true _ _ |>.mp inside).1
  simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at h
  exact h

omit [Fintype Seed] in
theorem shared (hr : 0 ≤ r) {i j : Seed} {y z : Y} (hy : y ∈ s i) (hz : z ∈ s j)
    (a : dist x y ≤ 200*r) (b : dist x z ≤ 2*r) :
    originalFullSeedOwner851 s r i = originalFullSeedOwner851 s r j := by
  by_cases h : i = j
  · rw [h]
  have e : x ∈ originalFullSeedHalo851 s r i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩
  have f : x ∈ originalFullSeedHalo851 s r j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,by linarith⟩
  apply SimpleGraph.ConnectedComponent.eq.mpr
  apply SimpleGraph.Adj.reachable
  exact ⟨h,fun hd => (Finset.disjoint_left.mp hd) e f⟩

include inside in
theorem away (hr : 0 ≤ r) (j : Seed) (z : Y) (hz : z ∈ s j) : 2*r < dist x z := by
  classical
  obtain ⟨i,hi,y,hy,hd⟩ := near inside
  by_contra! h
  have hj := (shared hr hy hz hd h).symm.trans hi
  have hm : actualInnerUnionMask s r o x = true := by
    apply (actualInnerUnionMem _ _ _ _).mpr
    exact ⟨actualInnerOwner s r j,Finset.mem_image.mpr ⟨j,(nativeOwnerMembership _ _ _ _).mpr hj,rfl⟩,
      (actualInnerMaskMem _ _ _ _).mpr ⟨j,rfl,z,hz,h⟩⟩
  simp [annulus,outerOwner,hm] at inside

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.near
#print axioms XuGap.SeedAnnulus.shared
#print axioms XuGap.SeedAnnulus.away
