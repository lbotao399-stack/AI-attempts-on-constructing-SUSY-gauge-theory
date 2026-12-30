import OriginalActualNativeOwnerFineCount851

/-! Fully bound local actual fine reserve: native selector geometry
and the original pre-L true M carry coefficients imply the full local
fine lower bound. No independent hV/hcount or scalar hEnergy input. -/
namespace XuGap.ActualOwnerFineFromCarry851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualCompleteFineReserve851 ActualOwnerFineAbsorption851
 ActualNativeReserveFromCarry851 ActualNativeOwnerFineCount851 ActualOwnerFineReserve851
 ActualFailedSelectorWitnessPrice851 ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def nativeCountCap:ℝ:=256*256*(max 1 X.rsel)^4

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem actualOwnerFineFromCarry (A:Finset F)(δ Lcap Bfine Cpath:ℝ)
    (hcd:0≤X.cd)(hL:0≤Lcap)(hB:0≤Bfine)(ht:0<X.t)(hs:0<X.rsel)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hC:0≤Cpath)
    (hell:∀ p:C,∀ a:Fin 3,∑ q:C×Fin 3,|X.ellc (p,a) q| * Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (hM:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,∑ q:CC C,|X.M (.inl (p,i,a)) q|≤Bfine)
    (hpreQuad:24*Bfine*carryCap X Lcap≤Real.sqrt X.cd*δ)
    (hpreLinear:12*Bfine*carryCap X Lcap*Real.sqrt X.cd≤X.bf)
    (hpreOmit:24*Bfine*carryCap X Lcap*Cpath*(nativeCountCap X+1)≤X.bf)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hface:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hOwner:∀ p∈D X,p∈A→∃ q∈S X,q∈A ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)))
    (hClosure:∀ p∈D X∩A,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉A→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0):
    (∑ p∈A,weakSeedReserve X δ p)+(X.bf*X.t/4)*(∑ q∈S X∩A,chord (X.fineGroup q))≤∑ p∈A,fineEnergy X.eval p:=by
  have hv:0≤fineVcap X Lcap Bfine:=by
    unfold fineVcap
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (carryCapNonneg X Lcap)) ht.le
  have hQuad:12*fineVcap X Lcap Bfine≤Real.sqrt X.cd*δ*X.t:=by
    unfold fineVcap
    nlinarith only [mul_le_mul_of_nonneg_right hpreQuad ht.le]
  have hLin:6*fineVcap X Lcap Bfine*Real.sqrt X.cd≤X.bf*X.t:=by
    unfold fineVcap
    nlinarith only [mul_le_mul_of_nonneg_right hpreLinear ht.le]
  have hcount:X.t^2*((D X∩A).card:ℝ)≤nativeCountCap X*X.t*(∑ q∈S X∩A,chord (X.fineGroup q)):=
    actualOwnerNativeCount X A ht hs hface hd hOwner
  have hbase:=actualOwnerFineAggregate X A δ (fineVcap X Lcap Bfine) Cpath (nativeCountCap X)
    hcd hv ht hC hQuad hLin (fineCarryBound X Lcap Bfine hL hB ht.le hTc hfit hell hM) hrow hcol hClosure hcount
  exact absorbActualOwnerFine X A δ (fineVcap X Lcap Bfine) Cpath (nativeCountCap X)
    (carryAbsorptionPrice X Lcap Bfine Cpath (nativeCountCap X) ht.le hpreOmit) hbase

end
end XuGap.ActualOwnerFineFromCarry851
#print axioms XuGap.ActualOwnerFineFromCarry851.actualOwnerFineFromCarry
