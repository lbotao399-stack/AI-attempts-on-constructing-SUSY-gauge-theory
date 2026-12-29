import XuGap.ActualCommonRNSpectralCompactSymbol
import XuGap.CyclicGraph
noncomputable section
open Set Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
def actualCompactSelectedRead (f:C_c(FourMomentum,ℝ)):K→L[ℂ]K:=
  R ⟨S.read (actualCompactRealSymbol f),hMem f⟩

variable (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))

include hAR in
omit [CompleteSpace H] [CompleteSpace K] in
theorem actualCompactSelectedRead_add (f g:C_c(FourMomentum,ℝ)):
    actualCompactSelectedRead S B R hMem (f+g)=actualCompactSelectedRead S B R hMem f+actualCompactSelectedRead S B R hMem g:=by
  have he:S.read (actualCompactRealSymbol (f+g))=S.read (actualCompactRealSymbol f)+S.read (actualCompactRealSymbol g):=by
    rw [show actualCompactRealSymbol (f+g)=(fun p=>actualCompactRealSymbol f p+actualCompactRealSymbol g p) from by ext p; simp [actualCompactRealSymbol,Complex.ofReal_add]]
    exact S.read_addition (actualCompactRealSymbol_bounded f) (actualCompactRealSymbol_bounded g)
  unfold actualCompactSelectedRead
  convert hAR ⟨_,hMem f⟩ ⟨_,hMem g⟩ using 2
  exact Subtype.ext he

include hCR in
omit [CompleteSpace H] [CompleteSpace K] in
theorem actualCompactSelectedRead_smul (c:ℝ) (f:C_c(FourMomentum,ℝ)):
    actualCompactSelectedRead S B R hMem (c•f)=(c:ℂ)•actualCompactSelectedRead S B R hMem f:=by
  have he:S.read (actualCompactRealSymbol (c•f))=(c:ℂ)•S.read (actualCompactRealSymbol f):=by
    rw [show actualCompactRealSymbol (c•f)=(fun p=>(c:ℂ)*actualCompactRealSymbol f p) from by ext p; simp [actualCompactRealSymbol,Complex.ofReal_mul]]
    exact S.scale _ (actualCompactRealSymbol_bounded f)
  unfold actualCompactSelectedRead
  convert hCR (c:ℂ) ⟨_,hMem f⟩ using 2
  exact Subtype.ext he

include hMR in
omit [CompleteSpace H] [CompleteSpace K] in
theorem actualCompactSelectedRead_mul (f g:C_c(FourMomentum,ℝ)):
    actualCompactSelectedRead S B R hMem (f*g)=actualCompactSelectedRead S B R hMem f*actualCompactSelectedRead S B R hMem g:=by
  have he:S.read (actualCompactRealSymbol (f*g))=S.read (actualCompactRealSymbol f)*S.read (actualCompactRealSymbol g):=by
    rw [show actualCompactRealSymbol (f*g)=(fun p=>actualCompactRealSymbol f p*actualCompactRealSymbol g p) from by ext p; simp [actualCompactRealSymbol,Complex.ofReal_mul]]
    exact S.mul (actualCompactRealSymbol_bounded f) (actualCompactRealSymbol_bounded g)
  unfold actualCompactSelectedRead
  convert hMR ⟨_,hMem f⟩ ⟨_,hMem g⟩ using 2
  exact Subtype.ext he

include hSR in
theorem actualCompactSelectedRead_star (f:C_c(FourMomentum,ℝ)):
    star (actualCompactSelectedRead S B R hMem f)=actualCompactSelectedRead S B R hMem f:=by
  have he:star (S.read (actualCompactRealSymbol f))=S.read (actualCompactRealSymbol f):=by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext u
    apply sub_eq_zero.mp
    have hr (v:H):⟪v,ContinuousLinearMap.adjoint (S.read (actualCompactRealSymbol f)) u⟫_ℂ=⟪v,S.read (actualCompactRealSymbol f) u⟫_ℂ:=by
      rw [ContinuousLinearMap.adjoint_inner_right]
      simpa [actualCompactRealSymbol] using S.starLaw (actualCompactRealSymbol_bounded f) v u
    let z:=ContinuousLinearMap.adjoint (S.read (actualCompactRealSymbol f)) u-S.read (actualCompactRealSymbol f) u
    have hz:⟪z,z⟫_ℂ=0:=by
      change ⟪z,ContinuousLinearMap.adjoint (S.read (actualCompactRealSymbol f)) u-S.read (actualCompactRealSymbol f) u⟫_ℂ=0
      rw [inner_sub_right,hr,sub_self]
    exact inner_self_eq_zero.mp hz
  unfold actualCompactSelectedRead
  have eq: (⟨star (S.read (actualCompactRealSymbol f)),hS ⟨_,hMem f⟩⟩:closure (range B))=⟨_,hMem f⟩:=Subtype.ext he
  rw [←hSR,eq]
#print axioms XuGap.actualCompactSelectedRead_add
#print axioms XuGap.actualCompactSelectedRead_smul
#print axioms XuGap.actualCompactSelectedRead_mul
#print axioms XuGap.actualCompactSelectedRead_star
end XuGap
