import SeedBudget.Torus

/-! Count each full component by the sites of its own seeds. Shared sites and repeated labels cost no extra halo. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open NativeSchwartz ActualSeedOwnerCardinality851 ActualGeneratedOwnerModulus851
variable {Y Seed I : Type} [PseudoMetricSpace Y] [Fintype Y]
    {sites : Seed → Finset Y} {r : ℝ} {h k : ℕ}

omit [PseudoMetricSpace Y] [Fintype Y] in
theorem union_bound {s : Finset I} {f : I → Finset Y} [DecidableEq Y] {b : ℝ}
    (hb : ∀ i ∈ s, ((f i).card : ℝ) ≤ b) :
    ((s.biUnion f).card : ℝ) ≤ b * s.card := by
  refine (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_biUnion_le (s := s) (t := f))).trans ?_
  rw [Nat.cast_sum]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum hb

def region (sites : Seed → Finset Y) (r : ℝ) (s : Finset Seed) : Finset Y := by
  classical exact s.biUnion (originalFullSeedHalo851 sites r)

theorem in_region (s : Finset Seed) (x : Y) :
    x ∈ region sites r s ↔ ∃ i ∈ s, x ∈ originalFullSeedHalo851 sites r i := by
  classical exact Finset.mem_biUnion

theorem halo (hv : volume Y) (hr : 0 ≤ r) (hs : ∀ i, (sites i).card ≤ h) (i : Seed) :
    ((originalFullSeedHalo851 sites r i).card : ℝ) ≤ h*(1000*r+1)^4 := by
  classical
  have hR : 0 ≤ 500*r := by positivity
  let f := fun x : Y => Finset.univ.filter (fun y => dist y x ≤ 500*r)
  have inc : originalFullSeedHalo851 sites r i ⊆ (sites i).biUnion f := by
    intro y hy
    obtain ⟨x,hx,hd⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
  refine ((Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card inc)).trans
    (union_bound (fun x _ => hv x _ hR))).trans ?_
  rw [show (2:ℝ)*(500*r)+1 = 1000*r+1 by ring,mul_comm]
  gcongr
  exact hs i

theorem region_bound (hv : volume Y) (hr : 0 ≤ r) (hs : ∀ i, (sites i).card ≤ h)
    (s : Finset Seed) :
    ((region sites r s).card : ℝ) ≤ h*(1000*r+1)^4*s.card := by
  classical exact union_bound (fun i _ => halo hv hr hs i)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.union_bound
#print axioms XuGap.SeedBudget.region
#print axioms XuGap.SeedBudget.in_region
#print axioms XuGap.SeedBudget.halo
#print axioms XuGap.SeedBudget.region_bound
