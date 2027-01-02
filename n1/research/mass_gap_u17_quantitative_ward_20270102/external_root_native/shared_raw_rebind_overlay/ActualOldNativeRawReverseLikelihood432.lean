import ActualOldNativeRawTaggedPredictorCore432
import OriginalActualGeneratedSeedGeometry851

/-! Staging import rebind: native raw likelihood uses only its
literal raw predictor/tag core and original physical site
labels. Avoid the unrelated duplicate forest/fine-center
geometry core. All numerical bodies below unchanged.
Literal original §7.1 fixed-U branch weights and §11.1 reverse
relative likelihood. The reverse uniform finite reference is not
replaced by forward normalization after moving-field substitution.
Physical site and bond tags are exactly the same as the raw predictor.
Relevant retained likelihood nonzero forces actual fallback eligibility. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U:Config n)(a:Site m→TagA)(b:Link m→TagB)

/-- Original site branch: ignored uniform reference on intact
minimizing branch, true eligible uniform conditional weight on failure. -/
def actualOldNativeRawSiteBranchWeight432(y:Site m)(tag:TagA):ℝ:=by
  classical
  exact if rawSiteOK432 G U y then actualOldUniformReference432 TagA tag
    else if rawSiteEligible432 G U y tag then ((Finset.univ.filter (rawSiteEligible432 G U y)).card:ℝ)⁻¹ else 0

/-- Original bond branch: intact reference or exact multiplicity
pushforward of J-fold actual box decoder. -/
def actualOldNativeRawBondBranchWeight432(e:Link m)(tag:TagB):ℝ:=by
  classical
  exact if rawBondOK432 G U a e then actualOldUniformReference432 TagB tag else rawBondWeight432 G e tag

def actualOldNativeRawSiteRelativeLikelihood432(y:Site m):ℝ:=
  (Fintype.card TagA:ℝ)*actualOldNativeRawSiteBranchWeight432 G U y (a y)

def actualOldNativeRawBondRelativeLikelihood432(e:Link m):ℝ:=
  (Fintype.card TagB:ℝ)*actualOldNativeRawBondBranchWeight432 G U a e (b e)

/-- Genuine physical key, with none for site weight and some μ
for actual positive link; no duplicate site or bond tag. -/
def actualOldNativeRawReverseLikelihood432(l:Site m×Option (Fin 4)):ℝ:=
  match l.2 with
  | none=>actualOldNativeRawSiteRelativeLikelihood432 G U a l.1
  | some μ=>actualOldNativeRawBondRelativeLikelihood432 G U a b (l.1,μ)

theorem actualOldNativeRawSiteLikelihoodFallback432(y:Site m)
    (hFail:¬rawSiteOK432 G U y)(hBad:¬rawSiteEligible432 G U y (a y)):
    actualOldNativeRawReverseLikelihood432 G U a b (y,none)=0:=by
  simp [actualOldNativeRawReverseLikelihood432,actualOldNativeRawSiteRelativeLikelihood432,
    actualOldNativeRawSiteBranchWeight432,hFail,hBad]

theorem actualOldNativeRawSiteLikelihoodNonzeroEligible432(y:Site m)
    (hN:actualOldNativeRawReverseLikelihood432 G U a b (y,none)≠0)
    (hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=by
  by_contra h
  exact hN (actualOldNativeRawSiteLikelihoodFallback432 G U a b y hFail h)

theorem actualOldNativeRawSiteLikelihoodMin432(y:Site m)(hOK:rawSiteOK432 G U y):
    actualOldNativeRawReverseLikelihood432 G U a b (y,none)=1:=by
  simp [actualOldNativeRawReverseLikelihood432,actualOldNativeRawSiteRelativeLikelihood432,
    actualOldNativeRawSiteBranchWeight432,hOK,actualOldUniformReference432,
    show (Fintype.card TagA:ℝ)≠0 by exact_mod_cast Fintype.card_ne_zero]

theorem actualOldNativeRawBondLikelihoodMin432(e:Link m)(hOK:rawBondOK432 G U a e):
    actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2)=1:=by
  simp [actualOldNativeRawReverseLikelihood432,actualOldNativeRawBondRelativeLikelihood432,
    actualOldNativeRawBondBranchWeight432,hOK,actualOldUniformReference432,
    show (Fintype.card TagB:ℝ)≠0 by exact_mod_cast Fintype.card_ne_zero]

theorem actualOldNativeRawSiteLikelihoodWeight432(y:Site m):
    actualOldUniformReference432 TagA (a y)*actualOldNativeRawReverseLikelihood432 G U a b (y,none)=
    actualOldNativeRawSiteBranchWeight432 G U y (a y):=by
  unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawSiteRelativeLikelihood432 actualOldUniformReference432
  dsimp only
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card TagA:ℝ)≠0),one_mul]

theorem actualOldNativeRawBondLikelihoodWeight432(e:Link m):
    actualOldUniformReference432 TagB (b e)*actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2)=
    actualOldNativeRawBondBranchWeight432 G U a e (b e):=by
  unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawBondRelativeLikelihood432 actualOldUniformReference432
  dsimp only
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card TagB:ℝ)≠0),one_mul]

/-- If the actual retained owner REQUIRED product is nonzero, every
retained failing physical site is genuinely eligible. If it omits a
site, no conclusion is made there. -/
theorem actualOldNativeRawLikelihoodProductEligible432
    (keys:Finset (Site m×Option (Fin 4)))
    (hN:(∏l∈keys,actualOldNativeRawReverseLikelihood432 G U a b l)≠0)
    (y:Site m)(hy:(y,none)∈keys)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=by
  apply actualOldNativeRawSiteLikelihoodNonzeroEligible432 G U a b y _ hFail
  intro hz
  exact hN (Finset.prod_eq_zero hy hz)

/-- Full genuine original site/bond likelihood product gives global
eligibility on every failed site. This is a pointwise support statement,
not a normalization claim after physical coordinate substitution. -/
theorem actualOldNativeRawLikelihoodFullProductEligible432
    (hN:(∏l:Site m×Option (Fin 4),actualOldNativeRawReverseLikelihood432 G U a b l)≠0)
    (y:Site m)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=
  actualOldNativeRawLikelihoodProductEligible432 G U a b Finset.univ hN y (Finset.mem_univ _) hFail

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteLikelihoodNonzeroEligible432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteLikelihoodMin432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawBondLikelihoodMin432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteLikelihoodWeight432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawBondLikelihoodWeight432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawLikelihoodProductEligible432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawLikelihoodFullProductEligible432
