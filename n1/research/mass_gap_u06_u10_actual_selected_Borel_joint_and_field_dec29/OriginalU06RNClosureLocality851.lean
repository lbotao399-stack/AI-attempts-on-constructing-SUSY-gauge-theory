import XuGap.OriginalU06RNClosureProduct851
import XuGap.ActualCommonRNLocalityClosure
namespace XuGap
noncomputable section
open Filter Topology Set
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S:UnitResolution H} {T:UnitResolution K}
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hD:∀ x y,dist (R x) (R y)≤dist x y)
  (A C:ActualRNFullFieldRegister S) (a c:ActualRNFullFieldRegister T)
  (hBand:∀ j,OriginalRNReadEq851 B R (S.band j) (T.band j))
  (hF:∀ j,OriginalRNReadEq851 B R (A.cols j) (a.cols j))
  (hG:∀ j,OriginalRNReadEq851 B R (C.cols j) (c.cols j))

include hMul hP hAdd hSmul hA hS hD hBand hF hG in
theorem originalRNClosureProductRead851 (j:ℕ):
    OriginalRNReadEq851 B R (originalRNFieldProduct851 A C j)
       (originalRNFieldProduct851 a c j):=
  originalRNReadEq_tsum851 B R hAdd hSmul hA hS hD _ _
    (originalRNFieldProduct_normSummable851 A C j)
    (fun k=>originalRNReadEq_mul851 B R hMul hP
      (originalRNReadEq_mul851 B R hMul hP (hF k) (hBand k)) (hG j))

include hMul hP hAdd hSmul hA hS hD hBand hF hG in
theorem originalRNClosureLocalProductEq851 (e:ℂ) (j:ℕ)
    (hOrig:originalRNFieldProduct851 A C j=e•originalRNFieldProduct851 C A j):
    originalRNFieldProduct851 a c j=e•originalRNFieldProduct851 c a j:=by
  have h1:=originalRNClosureProductRead851 B R hMul hP hAdd hSmul hA hS hD A C a c hBand hF hG j
  have h2:=originalRNClosureProductRead851 B R hMul hP hAdd hSmul hA hS hD C A c a hBand hG hF j
  have h3:=originalRNReadEq_sub851 B R hAdd hSmul hA hS h1 (originalRNReadEq_smul851 B R hSmul hS h2 e)
  have hn:=originalRNReadEq_norm851 B R hSmul hS hD h3
  rw [hOrig,sub_self,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

include hMul hP hAdd hSmul hA hS hD hBand hF hG in
/-- Exact original graded locality passes to the same selected physical
fields via actual norm-summed two-field columns. No independent
selected product or locality assumption. -/
theorem originalRNClosureLocality851
    (hAR:∀ j,A.cols j*S.band j=A.cols j) (hCR:∀ j,C.cols j*S.band j=C.cols j)
    (haR:∀ j,a.cols j*T.band j=a.cols j) (hcR:∀ j,c.cols j*T.band j=c.cols j)
    (e:ℂ) (hLoc:A.act*C.act=e•(C.act*A.act)):
    a.act*c.act=e•(c.act*a.act):=by
  apply actualRNGraphLaw_local T a.act c.act e (fun r=>a.M r+2) (fun r=>c.M r+2)
      (fun r=>2*a.L r) (fun r=>2*c.L r) (fun r=>by have h:=a.Lnonneg r;positivity)
      (fun r=>by have h:=c.Lnonneg r;positivity) a.bound c.bound
  intro j v
  have h:=originalRNClosureLocalProductEq851 B R hMul hP hAdd hSmul hA hS hD A C a c hBand hF hG e j
    (originalRNFieldProduct_local851 A C hAR hCR e hLoc j)
  apply Subtype.ext
  change (a.act (c.act (⟨T.band j v,T.band_smooth j v⟩:T.smooth)):K)-
    e•(c.act (a.act (⟨T.band j v,T.band_smooth j v⟩:T.smooth)):K)=0
  rw [←originalRNFieldProduct_onBand851 a c hcR,←originalRNFieldProduct_onBand851 c a haR,h,ContinuousLinearMap.smul_apply,sub_self]

#print axioms originalRNClosureProductRead851
#print axioms originalRNClosureLocalProductEq851
#print axioms originalRNClosureLocality851
end
end XuGap
