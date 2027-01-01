import SeedAffected.Volume

/-! Use the full physical threshold test at radius four fifths of r, before restricting its witnesses to the owner. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualPhysicalRowsBuild851 ActualOwnerMismatchDefectPrice851
  ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851 SeedReserves
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d r L σ box : ℝ} {J : ℕ} {region : Finset C}
open SeedBudget
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C)
    {Y : Type} [PseudoMetricSpace Y] (p : F → Y) (e : B → Y) (g : C → Y)

def Large (r u : ℝ) (q : C) : Prop :=
  (∃ i, dist (g q) (p i) ≤ 4*r/5 ∧ u < rf X i) ∨
    (∃ i, dist (g q) (e i) ≤ 4*r/5 ∧ u < rn X i)

def active (r u : ℝ) : Finset C := by
  classical exact Ac.filter (Large X p e g r u)

def other (r u : ℝ) : Finset C := by
  classical exact Ac.filter (fun q => ¬Large X p e g r u q)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero m] in
theorem active_sub : active X Ac p e g r u ⊆ Ac := by
  classical exact Finset.filter_subset _ _

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [NeZero m] in
theorem other_sub : other X Ac p e g r u ⊆ Ac := by
  classical exact Finset.filter_subset _ _

theorem partition [DecidableEq C] :
    lossOwner X (active X Ac p e g r u) δ + lossOwner X (other X Ac p e g r u) δ =
      lossOwner X Ac δ := by
  classical exact Finset.sum_filter_add_sum_filter_not Ac (Large X p e g r u) (loss X δ)

omit [Fintype F] [Fintype B] [Fintype K] [NeZero m] in
theorem active_count [Fintype Y] {k : ℕ} (hv : volume Y)
    (sl : slots Finset.univ (fun q => {g q}) k) (hr : 1 ≤ r)
    (keep : Holds X Af Ab Ac p e g r W) (hf : X.t ≤ u) (hn : 2*(W*X.t) ≤ u) :
    ((active X Ac p e g r u).card : ℝ) ≤ (k:ℝ)*3^4*r^4*many X Af Ab u := by
  classical
  let S := (above Af (rf X) u).disjSum (above Ab (rn X) u)
  have c : S.card = many X Af Ab u := Finset.card_disjSum _ _
  have h := in_balls g hv sl (active X Ac p e g r u) S (Sum.elim p e)
    (by positivity : 0 ≤ 4*r/5) (by
      intro q hq
      obtain ⟨ha,h⟩ := Finset.mem_filter.mp hq
      rcases h with ⟨i,hi,h⟩|⟨i,hi,h⟩
      · exact ⟨.inl i,Finset.inl_mem_disjSum.mpr
          (Finset.mem_filter.mpr ⟨keep.fine q ha i hi (hf.trans_lt h),h⟩),hi⟩
      exact ⟨.inr i,Finset.inr_mem_disjSum.mpr
        (Finset.mem_filter.mpr ⟨keep.noise q ha i hi (hn.trans_lt h),h⟩),hi⟩)
  rw [c] at h
  refine h.trans ?_
  rw [mul_assoc (k:ℝ) (3^4),← mul_pow]
  gcongr
  linarith only [hr]

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.Large
#print axioms XuGap.SeedAffected.active
#print axioms XuGap.SeedAffected.other
#print axioms XuGap.SeedAffected.active_sub
#print axioms XuGap.SeedAffected.other_sub
#print axioms XuGap.SeedAffected.partition
#print axioms XuGap.SeedAffected.active_count
