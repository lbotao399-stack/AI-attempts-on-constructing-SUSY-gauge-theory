import OriginalActualNativeSelectorCut851
import OriginalActualOwnerRawFromNative851

/-! Both omitted secondary selectors and actual truncated transport
columns use the same original H2 joined owner, prior to numerical
absolute sums. True possible physical path roster gives the explicit
r/50 cut; compact chord supplies the selector counterpart. -/
namespace XuGap.ActualNativeOwnerSupport851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualNativeOwnerFineCount851 ActualNativeFaceSelectorBall851
 ActualNativeH2OwnerJoin851 ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
 ActualNativeSelectorCut851
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
theorem actualTransportOwnerClosure (A:Finset F)(R c:ℝ)(hR:0<R)(hc:0≤c)(hcR:2*c≤R)
    (hSeed:∀ p∈D X∩A,∃ s∈A,(nativeSupDist (fineAnchor X s) (fineAnchor X p):ℝ)≤2*R+c)
    (hJoin:∀ s∈A,∀ q∈S X,(nativeSupDist (fineAnchor X s) (fineAnchor X q):ℝ)≤20*R → q∈A)
    (hPath:∀ p:F,∀ a:Fin 3,∀ q:F×Fin 3,X.ell (p,a) q≠0 →
      (nativeSupDist (fineAnchor X p) (fineAnchor X q.1):ℝ)≤R/50+c)
    (p:F)(hp:p∈D X∩A)(a:Fin 3)(q:F×Fin 3)(hq:q.1∉A)(hstrong:X.t<chord (X.fineGroup q.1)):
    X.ell (p,a) q=0:=by
  by_contra h
  obtain ⟨s,hsA,hsp⟩:=hSeed p hp
  have hqS:q.1∈S X:=by simp [S,strong,hstrong]
  exact hq (hJoin s hsA q.1 hqS (actualNearOwnerJoin (fineAnchor X s) (fineAnchor X p) (fineAnchor X q.1)
    R c hR hc hsp (hPath p a q h) hcR))

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
theorem actualBothOwnerClosures (A:Finset F)(R c:ℝ)(hR:0<R)(hc:0≤c)(hcR:2*c≤R)
    (ht:0<X.t)(hs:0<X.rsel)(hdelay:X.rsel*Real.log (2/X.t)≤R/50+c)
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hSeed:∀ p∈D X∩A,∃ s∈A,(nativeSupDist (fineAnchor X s) (fineAnchor X p):ℝ)≤2*R+c)
    (hJoin:∀ s∈A,∀ q∈S X,(nativeSupDist (fineAnchor X s) (fineAnchor X q):ℝ)≤20*R → q∈A)
    (hPath:∀ p:F,∀ a:Fin 3,∀ q:F×Fin 3,X.ell (p,a) q≠0 →
      (nativeSupDist (fineAnchor X p) (fineAnchor X q.1):ℝ)≤R/50+c):
    (∀ p∈D X,p∈A→∃ q∈S X,q∈A ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t))) ∧
    (∀ p∈D X∩A,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉A→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0):=by
  exact ⟨actualWitnessAssigned X A R c ht hs hR hc hcR hd
    (fun q hq=>actualSelectorCut X R c ht hs.le hdelay q hq) hSeed hJoin,
    actualTransportOwnerClosure X A R c hR hc hcR hSeed hJoin hPath⟩

end
end XuGap.ActualNativeOwnerSupport851
#print axioms XuGap.ActualNativeOwnerSupport851.actualTransportOwnerClosure
#print axioms XuGap.ActualNativeOwnerSupport851.actualBothOwnerClosures
