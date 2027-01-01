import ActualOldNativeRawReverseLikelihoodLaw432
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Fixed original U forward tag law, before any moving-field
substitution. Exact conditional site/bond finite product and original
uniform-reference relative likelihood factorization. -/
noncomputable section
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U:Config n)

def actualOldNativeRawJointTagWeight432(a:Site m→TagA)(b:Link m→TagB):ℝ:=
  (∏ y:Site m,actualOldNativeRawSiteBranchWeight432 G U y (a y))*
    (∏ e:Link m,actualOldNativeRawBondBranchWeight432 G U a e (b e))

theorem actualOldNativeRawJointTagWeightNonneg432(a:Site m→TagA)(b:Link m→TagB):
    0≤actualOldNativeRawJointTagWeight432 G U a b:=by
  exact mul_nonneg
    (Finset.prod_nonneg (fun y _=>actualOldNativeRawSiteBranchWeightNonneg432 G U y (a y)))
    (Finset.prod_nonneg (fun e _=>actualOldNativeRawBondBranchWeightNonneg432 G U a e (b e)))

theorem actualOldNativeRawJointTagWeightUnit432
    (hne:∀y:Site m,¬rawSiteOK432 G U y→∃t,rawSiteEligible432 G U y t):
    ∑a:Site m→TagA,∑b:Link m→TagB,actualOldNativeRawJointTagWeight432 G U a b=1:=by
  classical
  have hb (a:Site m→TagA):
      (∑b:Link m→TagB,∏ e:Link m,actualOldNativeRawBondBranchWeight432 G U a e (b e))=1:=by
    rw [←Fintype.prod_sum]
    simp_rw [actualOldNativeRawBondBranchWeightUnit432 G U a]
    simp
  calc
    _=∑a:Site m→TagA,∏y:Site m,actualOldNativeRawSiteBranchWeight432 G U y (a y):=by
      apply Finset.sum_congr rfl
      intro a _
      unfold actualOldNativeRawJointTagWeight432
      rw [←Finset.mul_sum,hb,mul_one]
    _=∏ y:Site m,∑t:TagA,actualOldNativeRawSiteBranchWeight432 G U y t:=
      (Fintype.prod_sum _).symm
    _=1:=by
      simp_rw [fun y=>actualOldNativeRawSiteBranchWeightUnit432 G U y (hne y)]
      simp

theorem actualOldNativeRawJointTagRelativeFactor432(a:Site m→TagA)(b:Link m→TagB):
    ((∏ y:Site m,actualOldUniformReference432 TagA (a y))*
      (∏ e:Link m,actualOldUniformReference432 TagB (b e)))*
    (∏ l:Site m×Option (Fin 4),actualOldNativeRawReverseLikelihood432 G U a b l)=
      actualOldNativeRawJointTagWeight432 G U a b:=by
  classical
  have hkey:
      (∏ l:Site m×Option (Fin 4),actualOldNativeRawReverseLikelihood432 G U a b l)=
      (∏ y:Site m,actualOldNativeRawReverseLikelihood432 G U a b (y,none))*
      (∏ e:Link m,actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2)):=by
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_option]
    rw [Finset.prod_mul_distrib]
    rw [Fintype.prod_prod_type (fun e:Link m=>actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2))]
  rw [hkey,actualOldNativeRawJointTagWeight432]
  calc
    _=((∏ y:Site m,actualOldUniformReference432 TagA (a y))*
        (∏ y:Site m,actualOldNativeRawReverseLikelihood432 G U a b (y,none)))*
      ((∏ e:Link m,actualOldUniformReference432 TagB (b e))*
        (∏ e:Link m,actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2))):=by ring
    _=_:=by
      rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
      simp_rw [actualOldNativeRawSiteLikelihoodWeight432 G U a b,
        actualOldNativeRawBondLikelihoodWeight432 G U a b]

end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawJointTagWeightNonneg432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawJointTagWeightUnit432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawJointTagRelativeFactor432
