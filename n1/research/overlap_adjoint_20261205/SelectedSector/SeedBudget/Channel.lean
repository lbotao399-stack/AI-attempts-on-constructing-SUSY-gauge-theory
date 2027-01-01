import SeedBudget.Outer

/-! Annular prices from individual anchored rows of the channel. The selected affine amplitude already contains its square root weight. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
  ActualInnerOwnerRefinement851 ActualCompulsoryOwnerFinal851
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    {Z : Type} (V1 : ActualOwnerValues (Z := Z) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {g₀ g r c t M σ : ℝ} {h f d a : ℕ}

def siteEnergy (z : Z) (i : H) (x : Y) :=
  G1.w i * rawOwnedEnergy (atSite x) (G1.fine i) (G1.noise i) (G1.coarse i)
    (G1.compl i) (V1.rows z i) + negativeAffine (atSite x) (G1.affine i) (G1.selected i) (V1.cur z i)

def annularEnergy (z : Z) (o : originalFullSeedComponent851 G1.sites G1.r) (i : H) :=
  let m := annulus G1.sites G1.r o
  G1.w i * rawOwnedEnergy m (G1.fine i) (G1.noise i) (G1.coarse i)
    (G1.compl i) (V1.rows z i) + negativeAffine m (G1.affine i) (G1.selected i) (V1.cur z i)

def loss (A r σ t : ℝ) := A*r^2*(t^3+t*Real.exp (-σ*r))

omit [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] in
theorem channel (z : Z) (o : originalFullSeedComponent851 G1.sites G1.r)
    (hv : volume Y) (hr : 1 ≤ G1.r) (hs : ∀ i, (G1.sites i).card ≤ h)
    (hM : 0 ≤ M) (ht : 0 < t) (i : H) (hw : 0 ≤ G1.w i)
    (ha : ∀ x, annulus G1.sites G1.r o x = true →
      -(G1.w i * loss M G1.r σ t) ≤ siteEnergy G1 V1 z i x) :
    -(G1.w i * (M*h*1001^4*G1.r^6*(t^3+t*Real.exp (-σ*G1.r))) *
      (nativeOwnerCount G1.sites G1.r o : ℝ)) ≤ annularEnergy G1 V1 z o i := by
  have e := Finset.sum_le_sum (s := Finset.univ.filter (fun x => annulus G1.sites G1.r o x = true))
    (fun x hx => ha x (Finset.mem_filter.mp hx).2)
  unfold annularEnergy
  dsimp only
  rw [← combine]
  refine le_trans ?_ e
  rw [Finset.sum_const,nsmul_eq_mul,mul_neg,neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_right (outer_count hv hr hs o)
    (show 0 ≤ G1.w i * loss M G1.r σ t by unfold loss; positivity)).trans ?_
  unfold loss
  exact le_of_eq (by ring)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.siteEnergy
#print axioms XuGap.SeedBudget.annularEnergy
#print axioms XuGap.SeedBudget.loss
#print axioms XuGap.SeedBudget.channel
