import XuGap.OriginalRNClosureReadNorm851
import XuGap.OriginalU06RNWardTestLimit851
namespace XuGap
noncomputable section
open Filter Topology Set Finset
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
  (Q:ActualRNDiagonalRegister S) (q:ActualRNDiagonalRegister T)
  (A C:ActualRNFullFieldRegister S) (a c:ActualRNFullFieldRegister T)
  (hBand:∀ j,OriginalRNReadEq851 B R (S.band j) (T.band j))
  (hQ:∀ j,OriginalRNReadEq851 B R (Q.col j) (q.col j))
  (hF:∀ j,OriginalRNReadEq851 B R (A.cols j) (a.cols j))
  (hG:∀ j,OriginalRNReadEq851 B R (C.cols j) (c.cols j))

include hMul hP hAdd hSmul hA hS hBand hQ hF hG in
omit [CompleteSpace H] [CompleteSpace K] in
theorem originalRNClosureWardRead851 (b:Bool) (j n:ℕ):
    OriginalRNReadEq851 B R
      ((∑ k∈range n,Q.col k*S.band k*A.cols j)-actualRNFieldParityScalar b•(A.cols j*Q.col j)-C.cols j)
      ((∑ k∈range n,q.col k*T.band k*a.cols j)-actualRNFieldParityScalar b•(a.cols j*q.col j)-c.cols j):=by
  apply originalRNReadEq_sub851 B R hAdd hSmul hA hS _ (hG j)
  apply originalRNReadEq_sub851 B R hAdd hSmul hA hS
  · apply originalRNReadEq_sum851 B R hAdd hSmul hA hS
    intro k _
    exact originalRNReadEq_mul851 B R hMul hP (originalRNReadEq_mul851 B R hMul hP (hQ k) (hBand k)) (hF j)
  · exact originalRNReadEq_smul851 B R hSmul hS (originalRNReadEq_mul851 B R hMul hP (hF j) (hQ j)) _

include hMul hP hAdd hSmul hA hS hD hBand hQ hF hG in
omit [CompleteSpace H] [CompleteSpace K] in
/-- Literal norm-closure read transfers the original Ward residual to
the selected physical fields, without including every residual as a
separate primitive or assuming equality of unbounded products. -/
theorem originalRNClosureWardLimit851 (b:Bool) (j:ℕ)
    (hOrig:Tendsto (fun n:ℕ=>(∑ k∈range n,Q.col k*S.band k*A.cols j)-
      actualRNFieldParityScalar b•(A.cols j*Q.col j)-C.cols j) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>(∑ k∈range n,q.col k*T.band k*a.cols j)-
      actualRNFieldParityScalar b•(a.cols j*q.col j)-c.cols j) atTop (𝓝 0):=
  originalRNReadEq_limitZero851 B R hSmul hS hD _ _
    (originalRNClosureWardRead851 B R hMul hP hAdd hSmul hA hS Q q A C a c hBand hQ hF hG b j) hOrig

#print axioms originalRNClosureWardRead851
#print axioms originalRNClosureWardLimit851
end
end XuGap
