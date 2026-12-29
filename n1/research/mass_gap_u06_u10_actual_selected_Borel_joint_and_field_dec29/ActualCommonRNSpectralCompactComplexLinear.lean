import XuGap.ActualCommonRNSpectralCompactComplexSquare
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))


include hAR in
omit [CompleteSpace H] [CompleteSpace K] in
theorem actualCompactSelectedComplexRead_add (f g:C_c(FourMomentum,ℂ)):
    actualCompactSelectedComplexRead S B R hMem hA hC (f+g)=actualCompactSelectedComplexRead S B R hMem hA hC f+actualCompactSelectedComplexRead S B R hMem hA hC g:=by
  have he:S.read (⇑(f+g))=S.read (⇑f)+S.read (⇑g):=
    S.read_addition (actualCompactComplex_bounded f) (actualCompactComplex_bounded g)
  unfold actualCompactSelectedComplexRead
  rw [←hAR]
  exact congrArg R (Subtype.ext he)

include hCR in
omit [CompleteSpace H] [CompleteSpace K] in
theorem actualCompactSelectedComplexRead_smul (c:ℂ) (f:C_c(FourMomentum,ℂ)):
    actualCompactSelectedComplexRead S B R hMem hA hC (c•f)=c•actualCompactSelectedComplexRead S B R hMem hA hC f:=by
  have he:S.read (⇑(c•f))=c•S.read (⇑f):=S.scale c (actualCompactComplex_bounded f)
  unfold actualCompactSelectedComplexRead
  rw [←hCR]
  exact congrArg R (Subtype.ext he)

include hAR hCR in
omit [CompleteSpace H] [CompleteSpace K] in
theorem actualCompactSelectedComplexRead_sub (f g:C_c(FourMomentum,ℂ)):
    actualCompactSelectedComplexRead S B R hMem hA hC (f-g)=actualCompactSelectedComplexRead S B R hMem hA hC f-actualCompactSelectedComplexRead S B R hMem hA hC g:=by
  rw [sub_eq_add_neg,←neg_one_smul ℂ g,actualCompactSelectedComplexRead_add S B R hMem hA hAR hC,actualCompactSelectedComplexRead_smul S B R hMem hA hC hCR]
  simp [sub_eq_add_neg]
#print axioms XuGap.actualCompactSelectedComplexRead_add
#print axioms XuGap.actualCompactSelectedComplexRead_smul
#print axioms XuGap.actualCompactSelectedComplexRead_sub
end XuGap
