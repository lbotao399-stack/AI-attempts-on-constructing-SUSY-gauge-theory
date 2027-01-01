import SeedBudget.AtSite

/-! Every annulus site lies in the actual physical support of its owner. Use the same four-dimensional cardinality bound. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open NativeSchwartz ActualSeedOwnerCardinality851 ActualGeneratedOwnerModulus851
variable {Y Seed I : Type} [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed]
    {sites : Seed → Finset Y} {r : ℝ} {h k : ℕ}

open ActualCompulsoryOwnerFinal851 ActualInnerUnionReserve851
  ActualSelectedEnergyRoster851 ActualOwnerEnergyExponential851

def annulus (sites : Seed → Finset Y) (r : ℝ) (o : originalFullSeedComponent851 sites r) :=
  outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o)

theorem outer_count (hv : volume Y) (hr : 1 ≤ r) (hs : ∀ i, (sites i).card ≤ h)
    (o : originalFullSeedComponent851 sites r) :
    ((Finset.univ.filter (fun x => annulus sites r o x = true)).card : ℝ) ≤
      h*1001^4*r^4*(nativeOwnerCount sites r o : ℝ) := by
  classical
  have inc : Finset.univ.filter (fun x => annulus sites r o x = true) ⊆
      region sites r (nativeOwnerSeeds sites r o) := by
    intro x hx
    have h200 := (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hx).2).1
    simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at h200
    obtain ⟨i,hi,y,hy,hd⟩ := h200
    exact (in_region _ _).mpr ⟨i,(nativeOwnerMembership _ _ _ _).mpr hi,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩⟩
  refine ((Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card inc)).trans
    (region_bound hv (zero_le_one.trans hr) hs _)).trans ?_
  unfold nativeOwnerCount
  rw [mul_assoc (h:ℝ) (1001^4),← mul_pow]
  have : 0 ≤ r := zero_le_one.trans hr
  gcongr
  linarith

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.annulus
#print axioms XuGap.SeedBudget.outer_count
