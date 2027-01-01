import OriginalActualOwnerRawFromNative851

/-! Actual elementary positive seed-count consequences of the six
physical row reserve, before the affected/unaffected losses are paid.
Actual weak fine, strong fine, noise and medium coarse sets are literal
native chord inequalities on one physical owner's assigned rosters. -/
namespace XuGap.ActualNativeOwnerSeedCount851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualCompleteFineReserve851 ActualOwnerFineAbsorption851
 ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851
open scoped BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def weakFineSet (A:Finset F)(δ:ℝ):Finset F:=by
  classical exact A.filter (fun p=>δ*X.t≤chord (X.fineGroup p) ∧ chord (X.fineGroup p)≤X.t)
def noiseSeedSet (A:Finset B)(δ:ℝ):Finset B:=by
  classical exact A.filter (fun p=>δ*X.t≤chord (X.noiseGroup p))
def mediumSet (A:Finset C)(δ:ℝ):Finset C:=by
  classical exact A.filter (fun p=>X.tc<chord (X.coarseGroup p) ∧ chord (X.coarseGroup p)≤δ)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero m] in
theorem weakFinePrice (A:Finset F)(δ:ℝ)(hcd:0≤X.cd)(ht:0≤X.t)(hδ:0≤δ):
    (X.cd*δ^2/4)*X.t^2*((weakFineSet X A δ).card:ℝ)≤∑ p∈A,weakSeedReserve X δ p:=by
  classical
  have he:(∑ p∈A,weakSeedReserve X δ p)=∑ p∈weakFineSet X A δ,X.cd*chord (X.fineGroup p)^2/4:=by
    rw [weakFineSet,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    unfold weakSeedReserve
    by_cases h:chord (X.fineGroup p)≤X.t <;> by_cases hh:δ*X.t≤chord (X.fineGroup p) <;> simp [h,hh]
  rw [he]
  have hconst:(X.cd*δ^2/4)*X.t^2*((weakFineSet X A δ).card:ℝ)=
      ∑ p∈weakFineSet X A δ,(X.cd*δ^2/4)*X.t^2:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hconst]
  apply Finset.sum_le_sum
  intro p hp
  have h:δ*X.t≤chord (X.fineGroup p):=(Finset.mem_filter.mp hp).2.1
  have hs:=pow_le_pow_left₀ (mul_nonneg hδ ht) h 2
  have hh:=mul_le_mul_of_nonneg_left hs (show 0≤X.cd/4 by positivity)
  nlinarith only [hh]

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
theorem strongFinePrice (A:Finset F)(hbf:0≤X.bf)(ht:0≤X.t):
    X.bf/4*X.t^2*((S X∩A).card:ℝ)≤(X.bf*X.t/4)*(∑ q∈S X∩A,chord (X.fineGroup q)):=by
  classical
  have h:(∑ q∈S X∩A,X.t)≤∑ q∈S X∩A,chord (X.fineGroup q):=by
    apply Finset.sum_le_sum
    intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2.le
  have hh:=mul_le_mul_of_nonneg_left h (show 0≤X.bf*X.t/4 by positivity)
  simp [Finset.sum_const,nsmul_eq_mul] at hh
  nlinarith only [hh]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
theorem noiseSeedPrice (A:Finset B)(δ:ℝ)(hκ:0≤X.κ)(ht:0≤X.t)(hδ:0≤δ):
    (X.κ*δ^2/4)*X.t^2*((noiseSeedSet X A δ).card:ℝ)≤∑ p∈A,noiseReserve X δ p:=by
  classical
  rw [noiseSeedSet]
  have he:(∑ p∈A,noiseReserve X δ p)=∑ p∈A.filter (fun p=>δ*X.t≤chord (X.noiseGroup p)),X.κ*chord (X.noiseGroup p)^2/4:=by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rfl
  rw [he]
  have hconst:(X.κ*δ^2/4)*X.t^2*((A.filter (fun p=>δ*X.t≤chord (X.noiseGroup p))).card:ℝ)=
      ∑ p∈A.filter (fun p=>δ*X.t≤chord (X.noiseGroup p)),(X.κ*δ^2/4)*X.t^2:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hconst]
  apply Finset.sum_le_sum
  intro p hp
  have h:δ*X.t≤chord (X.noiseGroup p):=(Finset.mem_filter.mp hp).2
  have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hδ ht) h 2) (show 0≤X.κ/4 by positivity)
  nlinarith only [hh]

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] in
theorem mediumPrice (A:Finset C)(δ:ℝ)(hcd:0≤X.cdc)(htc:0≤X.tc):
    X.cdc/4*X.tc^2*((mediumSet X A δ).card:ℝ)≤∑ q∈A,mediumReserve X δ q:=by
  classical
  have he:(∑ q∈A,mediumReserve X δ q)=∑ q∈mediumSet X A δ,X.cdc*X.tc*chord (X.coarseGroup q)/4:=by
    rw [mediumSet,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rfl
  rw [he]
  have hconst:X.cdc/4*X.tc^2*((mediumSet X A δ).card:ℝ)=∑ q∈mediumSet X A δ,X.cdc/4*X.tc^2:=by
    simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [hconst]
  apply Finset.sum_le_sum
  intro q hq
  have h:X.tc≤chord (X.coarseGroup q):=(Finset.mem_filter.mp hq).2.1.le
  have hh:=mul_le_mul_of_nonneg_left h (show 0≤X.cdc*X.tc/4 by positivity)
  nlinarith only [hh]

end
end XuGap.ActualNativeOwnerSeedCount851
#print axioms XuGap.ActualNativeOwnerSeedCount851.weakFinePrice
#print axioms XuGap.ActualNativeOwnerSeedCount851.strongFinePrice
#print axioms XuGap.ActualNativeOwnerSeedCount851.noiseSeedPrice
#print axioms XuGap.ActualNativeOwnerSeedCount851.mediumPrice
