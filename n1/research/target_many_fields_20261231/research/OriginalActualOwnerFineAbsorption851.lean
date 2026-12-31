import OriginalActualOwnerFineReserve851

/-! Actual local omitted-secondary charge is absorbed only from the
same owner's direct strong rows. The weak seed reserve stays separate.
The pre-L smallness of the coefficient is the true actual M carry. -/
namespace XuGap.ActualOwnerFineAbsorption851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualFineSeedReserve851 ActualCompleteFineReserve851
 ActualOwnerFineReserve851 ActualNativeReserveFromCarry851
open scoped BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def weakSeedReserve (δ:ℝ)(p:F):ℝ:=
  if chord (X.fineGroup p)≤X.t then
    if δ*X.t≤chord (X.fineGroup p) then X.cd*chord (X.fineGroup p)^2/4 else 0
  else 0

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero m] in
theorem directSeedSplit (δ:ℝ)(p:F):
    fineDirectReserve X δ p=weakSeedReserve X δ p+
      (if X.t<chord (X.fineGroup p) then X.bf*X.t*chord (X.fineGroup p)/2 else 0):=by
  unfold fineDirectReserve weakSeedReserve
  by_cases h:chord (X.fineGroup p)≤X.t
  · simp [h,not_lt_of_ge h]
  · simp [h,lt_of_not_ge h]

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
/-- Exact sum over the actual same assigned owner roster. -/
theorem directSeedSum (A:Finset F)(δ:ℝ):
    (∑ p∈A,fineDirectReserve X δ p)=
      (∑ p∈A,weakSeedReserve X δ p)+(X.bf*X.t/2)*
        (∑ p∈S X∩A,chord (X.fineGroup p)):=by
  classical
  simp only [directSeedSplit X δ,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  have hs:S X∩A=A.filter (fun p=>X.t<chord (X.fineGroup p)):=by
    ext p
    simp [S,ActualFailedSelectorWitnessPrice851.strong,and_comm]
  rw [hs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h:X.t<chord (X.fineGroup p)
  · simp [h]; ring
  · simp [h]

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem absorbActualOwnerFine (A:Finset F)(δ Vcap Cpath Ccount:ℝ)
    (habs:3*Vcap*Cpath*(Ccount+1)≤X.bf*X.t/4)
    (hbase:(∑ p∈A,fineDirectReserve X δ p)-
      3*Vcap*Cpath*(Ccount+1)*(∑ q∈S X∩A,chord (X.fineGroup q))
        ≤∑ p∈A,fineEnergy X.eval p):
    (∑ p∈A,weakSeedReserve X δ p)+(X.bf*X.t/4)*
      (∑ q∈S X∩A,chord (X.fineGroup q))≤∑ p∈A,fineEnergy X.eval p:=by
  rw [directSeedSum X A δ] at hbase
  have hs:0≤∑ q∈S X∩A,chord (X.fineGroup q):=
    Finset.sum_nonneg (fun q _=>Real.sqrt_nonneg _)
  have h:=mul_le_mul_of_nonneg_right habs hs
  nlinarith only [h,hbase]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
/-- Actual pre-L fine row gain makes the coefficient absorption true;
Lcap and Bfine are genuine row norm bounds, not independent energy. -/
theorem carryAbsorptionPrice (Lcap Bfine Cpath Ccount:ℝ)(ht:0≤X.t)
    (hpre:24*Bfine*carryCap X Lcap*Cpath*(Ccount+1)≤X.bf):
    3*fineVcap X Lcap Bfine*Cpath*(Ccount+1)≤X.bf*X.t/4:=by
  unfold fineVcap
  nlinarith only [mul_le_mul_of_nonneg_right hpre ht]
end
end XuGap.ActualOwnerFineAbsorption851
#print axioms XuGap.ActualOwnerFineAbsorption851.directSeedSplit
#print axioms XuGap.ActualOwnerFineAbsorption851.directSeedSum
#print axioms XuGap.ActualOwnerFineAbsorption851.absorbActualOwnerFine
#print axioms XuGap.ActualOwnerFineAbsorption851.carryAbsorptionPrice
