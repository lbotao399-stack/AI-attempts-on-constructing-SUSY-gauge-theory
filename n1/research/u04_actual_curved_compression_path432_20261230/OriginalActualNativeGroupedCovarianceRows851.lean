import OriginalActualNativeGroupedPathPrice851
import OriginalActualCompleteThreeListPrice948
import Mathlib.Tactic

/-! One actual physical grouped covariantization correction at each
lifted occurrence. The two routes are the actual ordered path product
and actual canonical direct route at the same lifted displacement.
Signed coefficient is their difference BEFORE absolute values. -/
namespace XuGap.ActualNativeGroupedCovarianceRows851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
 ActualNativeGroupedPathPrice851 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]
structure ActualLiftedOccurrence where
  path : List Step
  direct : List Step
  sameLift : SameLift path direct
  spinCoef : ℂ
  weight : ℝ
  weight_ge_one : 1≤weight

variable {P:Slot n→Slot n→Type}[∀i j,Fintype (P i j)]
variable (R:∀i j,P i j→ActualLiftedOccurrence)

def actualGroupedCovariancePath (U:Config n):PathMatrix (Slot n) (Slot n) where
  Path:=P
  finite _ _:=inferInstance
  coef i j p:=(R i j p).spinCoef*(actualRouteEntry U i.1 (R i j p).path i.2.2 j.2.2-
    actualRouteEntry U i.1 (R i j p).direct i.2.2 j.2.2)
  weight i j p:=(R i j p).weight
  weight_nonneg i j p:=zero_le_one.trans (R i j p).weight_ge_one

def actualGroupedReads (i j:Slot n)(p:P i j):List (Link n):=
  actualRouteReads i.1 (R i j p).path++actualRouteReads i.1 (R i j p).direct

def actualGroupedLengthMoment (i j:Slot n)(p:P i j):ℝ:=
  ‖(R i j p).spinCoef‖*((((R i j p).path.length+2*(R i j p).direct.length:ℕ):ℝ)^2)*(R i j p).weight

theorem actualGroupedCoefReads (U V:Config n)(i j:Slot n)(p:P i j)
    (h:∀l∈actualGroupedReads R i j p,U l=V l):
    (actualGroupedCovariancePath R U).coef i j p=(actualGroupedCovariancePath R V).coef i j p:=by
  simp only [actualGroupedCovariancePath]
  rw [actualRouteEntryReads U V _ _ _ _ (fun l hl=>h l (List.mem_append_left _ hl)),
      actualRouteEntryReads U V _ _ _ _ (fun l hl=>h l (List.mem_append_right _ hl))]

theorem actualGroupedPriceEntry (U:Config n)(d:ℝ)(hd:0≤d)
    (hweak:∀ x j i, ‖plaquette U x j i-1‖≤d)
    (i j:Slot n)(p:P i j):
    ‖(actualGroupedCovariancePath R U).coef i j p‖*(actualGroupedCovariancePath R U).weight i j p≤
      2*d*actualGroupedLengthMoment R i j p:=by
  simp only [actualGroupedCovariancePath,norm_mul,actualGroupedLengthMoment]
  have he:=actualSameLiftEntryPrice U i.1 (R i j p).path (R i j p).direct i.2.2 j.2.2 d hd (R i j p).sameLift hweak
  have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg (R i j p).spinCoef))
    (zero_le_one.trans (R i j p).weight_ge_one)
  exact hm.trans_eq (by ring)

theorem actualGroupedCovarianceBoth (U:Config n)(d K:ℝ)(hd:0≤d)
    (hweak:∀ x j i, ‖plaquette U x j i-1‖≤d)
    (hRow:∀i,∑j,∑p,actualGroupedLengthMoment R i j p≤K)
    (hCol:∀j,∑i,∑p,actualGroupedLengthMoment R i j p≤K):
    PathBoth (actualGroupedCovariancePath R U) (2*d*K):=by
  have h0:0≤2*d:=by positivity
  constructor
  · intro i
    unfold absPrice
    calc
      _≤∑j,∑p,2*d*actualGroupedLengthMoment R i j p:=Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun p _=>actualGroupedPriceEntry R U d hd hweak i j p))
      _=2*d*(∑j,∑p,actualGroupedLengthMoment R i j p):=by simp_rw [Finset.mul_sum]
      _≤2*d*K:=mul_le_mul_of_nonneg_left (hRow i) h0
  · intro j
    rw [absPrice_transposePath]
    simp only [Matrix.transpose_apply,absPrice]
    calc
      _≤∑i,∑p,2*d*actualGroupedLengthMoment R i j p:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun p _=>actualGroupedPriceEntry R U d hd hweak i j p))
      _=2*d*(∑i,∑p,actualGroupedLengthMoment R i j p):=by simp_rw [Finset.mul_sum]
      _≤2*d*K:=mul_le_mul_of_nonneg_left (hCol j) h0

end
end XuGap.ActualNativeGroupedCovarianceRows851
#print axioms XuGap.ActualNativeGroupedCovarianceRows851.actualGroupedCoefReads
#print axioms XuGap.ActualNativeGroupedCovarianceRows851.actualGroupedPriceEntry
#print axioms XuGap.ActualNativeGroupedCovarianceRows851.actualGroupedCovarianceBoth
