import SeedBudget.Placement

/-! The aggregate annular loss, reserve, three owner counts and final absorption are conclusions. The compulsory estimate is also produced with the cutoffs replaced by one. -/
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

variable {R : Rates} {z : Z} {o : originalFullSeedComponent851 G1.sites G1.r}
    (P : Placement G1 R) (pay : Paid R g₀ g G1.r t β)
    (e : Energy G1 V1 R t z o) (u : Ancillary G1 V1 R g₀ z o)

omit [Fintype Pr] in
include P pay e in
theorem annular_sum :
    -(R.reserve*t^2*(nativeOwnerCount G1.sites G1.r o:ℝ)) ≤
      ∑ i, annularEnergy G1 V1 z o i := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => channel G1 V1 z o P.ball pay.radius P.incident R.outer_nn pay.size i
      (P.weights i) (e.outer i))
  rw [Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.sum_mul,P.sum,one_mul] at h
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right pay.annular (Nat.cast_nonneg _))) h

def numerics (profile : Pr → ℂ)
    (unit : ∀ l ∈ generatedProfileRows G1.sites G1.r o G1.kindPr G1.anchorsPr, ‖profile l‖ ≤ 1) :
    GeneratedOwnerNumerics G1.sites G1.r o G1.fine G1.noise G1.coarse G1.compl G1.affine
      (V1.rows z) G1.w G1.selected (V1.cur z) (V1.mean z) β G1.frozen G1.fsite (V1.sg z)
      G1.anchorsDe G1.anchorsTag G1.anchorsPr G1.kindPr (V1.detLog z) (V1.likelihood z)
      profile R.reserve t where
  E := 2*R.reserve*t^2*(nativeOwnerCount G1.sites G1.r o:ℝ)
  L := R.reserve*t^2*(nativeOwnerCount G1.sites G1.r o:ℝ)
  G := frozenLog R g₀
  P := R.ancillary
  H0 := R.ancillary
  Bf := price R.anchors R.frozen G1.r
  Bd := price R.anchors R.paired G1.r
  Bt := price R.anchors R.tags G1.r
  hInner i := actualFullInnerRawReserve _ _ (zero_le_one.trans pay.radius) _ _ _ _ _ _ _ _ (e.inner i)
  hAnn := annular_sum G1 V1 P pay e
  hReserve := le_of_eq (by ring)
  hG := pay.frozen
  hP := R.ancillary_nn
  hH := R.ancillary_nn
  hsg := u.scale
  hdet := u.log
  hfactor := unit
  hl0 l hl := (u.tags l hl).1
  hl l hl := (u.tags l hl).2
  hF := frozen P.ball (zero_le_one.trans pay.radius) P.incident o P.frozen
  hD := queries P.ball (zero_le_one.trans pay.radius) P.incident o (fun _ => .pairedWindowLog) P.paired
  hT := queries P.ball (zero_le_one.trans pay.radius) P.incident o (fun _ => .likelihood) P.tags
  hAbsorb := pay.ancillary

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.annular_sum
#print axioms XuGap.SeedBudget.numerics
