import XuGap.ActualCommonRNSpectralCompactAction
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

include hCR in
theorem actualCompactSelectedRead_zero:
    actualCompactSelectedRead S B R hMem 0=0:=by
  have he:=actualCompactSelectedRead_smul S B R hMem hC hCR 0 0
  simpa using he

include hCR hD in
theorem actualCompactSelectedRead_cost (f:C_c(FourMomentum,ℝ)) (c:ℝ)
    (hc:∀ p,‖f p‖≤c):
    ‖actualCompactSelectedRead S B R hMem f‖≤c:=by
  have he:=hD ⟨S.read (actualCompactRealSymbol f),hMem f⟩ ⟨S.read (actualCompactRealSymbol 0),hMem 0⟩
  change dist (actualCompactSelectedRead S B R hMem f) (actualCompactSelectedRead S B R hMem 0)≤_ at he
  rw [actualCompactSelectedRead_zero S B R hMem hC hCR,dist_zero_right] at he
  have hz:S.read (actualCompactRealSymbol 0)=0:=by
    simpa [actualCompactRealSymbol] using S.zero
  have hdist:dist (⟨S.read (actualCompactRealSymbol f),hMem f⟩:closure (range B)) ⟨S.read (actualCompactRealSymbol 0),hMem 0⟩=‖S.read (actualCompactRealSymbol f)‖:=by
    change dist (S.read (actualCompactRealSymbol f)) (S.read (actualCompactRealSymbol 0))=_
    rw [hz,dist_zero_right]
  rw [hdist] at he
  exact he.trans (S.cost (actualCompactRealSymbol_bounded f) c (fun p=>by simpa [actualCompactRealSymbol] using hc p))

#print axioms XuGap.actualCompactSelectedRead_zero
#print axioms XuGap.actualCompactSelectedRead_cost
end XuGap
