import XuGap.ActualCommonRNSpectralCompactComplexSymbol
import XuGap.ActualCommonRNSpectralRiesz
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap

def actualCompactComplexConj (f:C_c(FourMomentum,ℂ)):C_c(FourMomentum,ℂ) where
  toContinuousMap:=⟨fun p=>star (f p),continuous_star.comp f.continuous⟩
  hasCompactSupport':=by
    change HasCompactSupport (star ∘ (f:FourMomentum→ℂ))
    exact f.hasCompactSupport.comp_left (star_zero ℂ)

def actualCompactComplexNormSq (f:C_c(FourMomentum,ℂ)):C_c(FourMomentum,ℝ) where
  toContinuousMap:=⟨fun p=>‖f p‖^2,by fun_prop⟩
  hasCompactSupport':=by
    change HasCompactSupport ((fun z:ℂ=>‖z‖^2) ∘ (f:FourMomentum→ℂ))
    exact f.hasCompactSupport.comp_left (by simp)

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

omit [CompleteSpace H] [CompleteSpace K] in
def actualCompactSelectedComplexRead (f:C_c(FourMomentum,ℂ)):K→L[ℂ]K:=
  R ⟨S.read (⇑f),actualCompactComplex_mem S B hMem hA hC f⟩

include hSR in
theorem actualCompactSelectedComplexRead_star (f:C_c(FourMomentum,ℂ)):
    actualCompactSelectedComplexRead S B R hMem hA hC (actualCompactComplexConj f)=
      star (actualCompactSelectedComplexRead S B R hMem hA hC f):=by
  have he:S.read (⇑(actualCompactComplexConj f))=star (S.read (⇑f)):=by
    rw [ContinuousLinearMap.star_eq_adjoint]
    ext u
    apply sub_eq_zero.mp
    have hr (v:H):⟪v,S.read (⇑(actualCompactComplexConj f)) u⟫_ℂ=⟪v,ContinuousLinearMap.adjoint (S.read (⇑f)) u⟫_ℂ:=by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (S.starLaw (actualCompactComplex_bounded f) v u).symm
    let z:=S.read (⇑(actualCompactComplexConj f)) u-ContinuousLinearMap.adjoint (S.read (⇑f)) u
    have hz:⟪z,z⟫_ℂ=0:=by
      change ⟪z,S.read (⇑(actualCompactComplexConj f)) u-ContinuousLinearMap.adjoint (S.read (⇑f)) u⟫_ℂ=0
      rw [inner_sub_right,hr,sub_self]
    exact inner_self_eq_zero.mp hz
  unfold actualCompactSelectedComplexRead
  rw [←hSR]
  exact congrArg R (Subtype.ext he)

include hMR hSR in
theorem actualSelectedCompactMeasure_complexSquare (v:K) (f:C_c(FourMomentum,ℂ)):
    ‖actualCompactSelectedComplexRead S B R hMem hA hC f v‖^2=
      ∫ q,‖f q‖^2 ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v:=by
  have e:actualCompactRealSymbol (actualCompactComplexNormSq f)=fun p=>star (f p)*f p:=by
    funext p
    change ((‖f p‖^2:ℝ):ℂ)=_ 
    exact_mod_cast (Complex.conj_mul' (f p)).symm
  have he:S.read (actualCompactRealSymbol (actualCompactComplexNormSq f))=
      S.read (⇑(actualCompactComplexConj f))*S.read (⇑f):=by
    rw [e]
    exact S.mul (actualCompactComplex_bounded (actualCompactComplexConj f)) (actualCompactComplex_bounded f)
  have hr:actualCompactSelectedRead S B R hMem (actualCompactComplexNormSq f)=
      actualCompactSelectedComplexRead S B R hMem hA hC (actualCompactComplexConj f)*
      actualCompactSelectedComplexRead S B R hMem hA hC f:=by
    unfold actualCompactSelectedRead actualCompactSelectedComplexRead
    rw [←hMR]
    exact congrArg R (Subtype.ext he)
  have ht:=actualSelectedCompactMeasure_read S B R hMem hA hAR hC hCR hM hMR hS hSR v (actualCompactComplexNormSq f)
  change (∫ q,‖f q‖^2 ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v)=_ at ht
  rw [ht,hr,actualCompactSelectedComplexRead_star S B R hMem hA hC hS hSR,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
#print axioms XuGap.actualCompactSelectedComplexRead_star
#print axioms XuGap.actualSelectedCompactMeasure_complexSquare
end XuGap
