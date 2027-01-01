import OriginalActualNativeOwnerFineCount851
import OriginalActualNativeCoarseReserve851
import OriginalActualNativeNoiseReserve851
import OriginalActualOwnerMismatchDefectPrice851
import OriginalActualEnergyOccurrence851

/-! Actual anchored six-row local owner reserve (10.11–14).
No independent total raw energy assumption. The remaining joint price
must be the true affected/unaffected mismatch, defect and coarse loss
on the same physical owner, not a global norm charged repeatedly. -/
namespace XuGap.ActualNativeOwnerRawReserve851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualCompleteFineReserve851 ActualOwnerFineAbsorption851
 ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851 ActualOwnerFineReserve851
 ActualNativeNoiseReserve851 ActualNativeCoarseReserve851 ActualOwnerMismatchDefectPrice851
 ActualEnergyOccurrence851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def mediumReserve (δ:ℝ)(q:C):ℝ:=
  if X.tc<chord (X.coarseGroup q) ∧ chord (X.coarseGroup q)≤δ then
    X.cdc*X.tc*chord (X.coarseGroup q)/4 else 0

def coarseLoss (δ:ℝ)(q:C):ℝ:=
  if chord (X.coarseGroup q)≤X.tc then X.cdc*chord (X.coarseGroup q)^4/8
  else if chord (X.coarseGroup q)≤δ then 0 else X.bc*X.tc*chord (X.coarseGroup q)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] in
theorem coarseReserveSplit (δ:ℝ)(q:C):coarseReserve X δ q=mediumReserve X δ q-coarseLoss X δ q:=by
  unfold coarseReserve mediumReserve coarseLoss
  by_cases h:chord (X.coarseGroup q)≤X.tc
  · simp [h,not_lt_of_ge h]; ring
  · by_cases hδ:chord (X.coarseGroup q)≤δ
    · simp [h,hδ,lt_of_not_ge h]
    · simp [h,hδ,lt_of_not_ge h]

/-- Six primitive physical rows, restricted to the same actual anchor
roster of one owner. The positive reserve is paid by the local actual
fine and noise rows and local medium flags. -/
def rawOwner (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K):ℝ:=
  (∑ p∈Af,fineEnergy X.eval p)+(∑ b∈Ab,noiseEnergy X.eval b)+
  (∑ q∈Ac,coarseEnergy X.eval q)+(∑ q∈Ac,mismatchEnergy X.eval q)+
  (∑ k∈Ak,complementEnergy X.eval k)+(∑ q∈Ac,defectEnergy X.eval q)

def positiveOwner (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(δf δb δc:ℝ):ℝ:=
  (∑ p∈Af,weakSeedReserve X δf p)+(X.bf*X.t/4)*(∑ q∈S X∩Af,chord (X.fineGroup q))+
  (∑ b∈Ab,noiseReserve X δb b)+(∑ q∈Ac,mediumReserve X δc q)

def lossOwner (Ac:Finset C)(δc:ℝ):ℝ:=
  ∑ q∈Ac,(coarseLoss X δc q+|mismatchEnergy X.eval q|+|defectEnergy X.eval q|)

/-- Actual finite raw reserve. One genuine joint loss price, with the
coarse third branch included once. All primitive positive inequalities
are the literal native rows, separately proved in this chain. -/
theorem actualRawOwnerPrice (Af:Finset F)(Ab:Finset B)(Ac:Finset C)(Ak:Finset K)
    (δf δb δc:ℝ)(hcd:0≤X.cdc)(htc:0≤X.tc)(hδ:δc≤1)(hbc:X.bc≤X.cdc/8)
    (hf:(∑ p∈Af,weakSeedReserve X δf p)+(X.bf*X.t/4)*(∑ q∈S X∩Af,chord (X.fineGroup q))≤∑ p∈Af,fineEnergy X.eval p)
    (hn:∀ b∈Ab,noiseReserve X δb b≤noiseEnergy X.eval b):
    positiveOwner X Af Ab Ac δf δb δc-lossOwner X Ac δc≤rawOwner X Af Ab Ac Ak:=by
  have hnoise:=Finset.sum_le_sum hn
  have hcoarse:(∑ q∈Ac,(mediumReserve X δc q-coarseLoss X δc q))≤∑ q∈Ac,coarseEnergy X.eval q:=by
    apply Finset.sum_le_sum
    intro q _
    rw [←coarseReserveSplit X]
    exact actualCoarseReserve X δc hcd htc hδ hbc q
  have hm:(∑ q∈Ac,-|mismatchEnergy X.eval q|)≤∑ q∈Ac,mismatchEnergy X.eval q:=
    Finset.sum_le_sum (fun q _=>neg_abs_le _)
  have hd:(∑ q∈Ac,-|defectEnergy X.eval q|)≤∑ q∈Ac,defectEnergy X.eval q:=
    Finset.sum_le_sum (fun q _=>neg_abs_le _)
  have hk:0≤∑ k∈Ak,complementEnergy X.eval k:=
    Finset.sum_nonneg (fun k _=>actualComplementNonnegative X.eval k)
  rw [Finset.sum_sub_distrib] at hcoarse
  rw [Finset.sum_neg_distrib] at hm hd
  unfold positiveOwner lossOwner rawOwner
  simp only [Finset.sum_add_distrib]
  linarith only [hf,hnoise,hcoarse,hm,hd,hk]

end
end XuGap.ActualNativeOwnerRawReserve851
#print axioms XuGap.ActualNativeOwnerRawReserve851.coarseReserveSplit
#print axioms XuGap.ActualNativeOwnerRawReserve851.actualRawOwnerPrice
