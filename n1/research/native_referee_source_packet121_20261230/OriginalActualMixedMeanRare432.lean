import OriginalActualMixedProducts432
import OriginalActualMixedWindowExterior432
import OriginalActualMeanResidualDerivative432
import Mathlib.Tactic
/-! True selected all-order residual mean formula from the same
actual rare exterior identity, not separately absolute large terms. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedMeanRare432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedWindowMean851 OriginalActualMixedPhysicalRows432 OriginalActualOrderedInverseWords432
 OriginalActualMixedWindowExterior432 OriginalActualMixedProducts432
 OriginalActualHeldDerivedInverse432
variable {M X:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def fullInverseMixed (w:Windows I G)(F:List M→Rows G R)(l:List M):Matrix G G ℝ:=
  wordSum (mixedGram w F) ((fullSelectedGram w (F []))⁻¹) (inverseWords l)

def mixedMean (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):G→ℝ:=
  -mixedMatVec (fun p=>(mixedWindowColumn w F O 0 p)ᵀ) (mixedSource w F) l

def mixedMeanResidual (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):G→ℝ:=
  mixedMatVec (mixedGram w F) (mixedMean w F O) l+mixedSource w F l

def mixedRareResidual (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):G→ℝ:=
  -mixedMatVec (mixedMatProd (mixedMatProd (mixedGram w F)
    (fun p=>(mixedExteriorDefect w F O 0 p)ᵀ)) (fullInverseMixed w F)) (mixedSource w F) l

theorem fullInverseMixed_empty (w:Windows I G)(F:List M→Rows G R):
    fullInverseMixed w F []=(fullSelectedGram w (F []))⁻¹:=by
  simp [fullInverseMixed,inverseWords,wordSum,signed,evalWord,evalPiece]

theorem fullInverseMixed_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(x y:G):
    HasDerivAt (fun t=>fullInverseMixed w (fun p=>F p t) l x y)
      (fullInverseMixed w (fun p=>F p s) (a::l) x y) s:=by
  let A:=fun p t=>mixedGram w (fun l=>F l t) p
  let Q:=fun t=>(fullSelectedGram w (F [] t))⁻¹
  have hA:∀p x y,HasDerivAt (fun t=>A p t x y) (A (a::p) s x y) s:=
    fun p=>actual_mixedGram_curve w F p a s hL
  let C:=fun t=>fullSelectedGram w (F [] t)
  have hC:∀x y,HasDerivAt (fun t=>C t x y) (A [a] s x y) s:=by
    intro i j
    simpa [A,C,actual_mixedGram_empty] using hA [] i j
  have hunit:IsUnit (C s).det:=(Matrix.isUnit_iff_isUnit_det _).mp hpos.self_of_nhds.isUnit
  have hQ:∀x y,HasDerivAt (fun t=>Q t x y) (-(Q s*A [a] s*Q s) x y) s:=
    actual_inverse_entry_from_covariance hC (Matrix.mul_nonsing_inv _ hunit) (Matrix.nonsing_inv_mul _ hunit)
      (hpos.mono fun t ht=>Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit))
  exact actual_repeated_inverse_curve A Q a s l hA hQ x y

theorem mixedMean_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G):
    mixedMean w F O []=actualFullMean (fullSelectedGram w (F [])) O (fullSelectedSource w (F [])):=by
  rw [mixedMean,mixedMatVec_empty,mixedWindowColumn_empty,actual_mixedSource_empty,actualFullMean,Matrix.neg_mulVec]

theorem mixedMean_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hf:∀p r,HasDerivAt (fun t=>(F p t).f r) ((F (a::p) s).f r) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(x:G):
    HasDerivAt (fun t=>mixedMean w (fun p=>F p t) O l x)
      (mixedMean w (fun p=>F p s) O (a::l) x) s:=by
  exact (mixedMatVec_curve (fun p t=>(mixedWindowColumn w (fun l=>F l t) O 0 p)ᵀ)
    (fun p t=>mixedSource w (fun l=>F l t) p) a s l
    (fun p i j=>mixedWindowColumn_curve w F O 0 s (by norm_num) a p hL hpos j i)
    (fun p=>actual_mixedSource_curve w F p a s hL hf) x).neg

theorem mixedMeanResidual_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hf:∀p r,HasDerivAt (fun t=>(F p t).f r) ((F (a::p) s).f r) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(x:G):
    HasDerivAt (fun t=>mixedMeanResidual w (fun p=>F p t) O l x)
      (mixedMeanResidual w (fun p=>F p s) O (a::l) x) s:=by
  exact (mixedMatVec_curve (fun p t=>mixedGram w (fun l=>F l t) p)
    (fun p t=>mixedMean w (fun l=>F l t) O p) a s l
    (fun p=>actual_mixedGram_curve w F p a s hL)
    (fun p=>mixedMean_curve w F O a s p hL hf hpos) x).add
      (actual_mixedSource_curve w F l a s hL hf x)

theorem mixedRareResidual_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hf:∀p r,HasDerivAt (fun t=>(F p t).f r) ((F (a::p) s).f r) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(x:G):
    HasDerivAt (fun t=>mixedRareResidual w (fun p=>F p t) O l x)
      (mixedRareResidual w (fun p=>F p s) O (a::l) x) s:=by
  let A:=fun p t=>mixedGram w (fun l=>F l t) p
  let E:=fun p t=>(mixedExteriorDefect w (fun l=>F l t) O 0 p)ᵀ
  let Q:=fun p t=>fullInverseMixed w (fun l=>F l t) p
  let AE:=fun p t=>mixedMatProd (fun l=>A l t) (fun l=>E l t) p
  let AEQ:=fun p t=>mixedMatProd (fun l=>AE l t) (fun l=>Q l t) p
  have hAE:∀p,∀i j,HasDerivAt (fun t=>AE p t i j) (AE (a::p) s i j) s:=
    fun p=>mixedMatProd_curve A E a s p (fun p=>actual_mixedGram_curve w F p a s hL)
      (fun p i j=>mixedExteriorDefect_curve w F O 0 s (by norm_num) a p hL hpos j i)
  have hAEQ:∀p,∀i j,HasDerivAt (fun t=>AEQ p t i j) (AEQ (a::p) s i j) s:=
    fun p=>mixedMatProd_curve AE Q a s p hAE (fun p=>fullInverseMixed_curve w F a s p hL hpos)
  exact (mixedMatVec_curve AEQ (fun p t=>mixedSource w (fun l=>F l t) p) a s l hAEQ
    (fun p=>actual_mixedSource_curve w F p a s hL hf) x).neg

theorem mixedRareResidual_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (hpos:(fullSelectedGram w (F [])).PosDef):
    mixedMeanResidual w F O []=mixedRareResidual w F O []:=by
  unfold mixedMeanResidual mixedRareResidual
  rw [mixedMatVec_empty,mixedMatVec_empty,mixedMatProd_empty,mixedMatProd_empty,mixedMean_empty,
      fullInverseMixed_empty,mixedExteriorDefect_empty,actual_mixedGram_empty,actual_mixedSource_empty]
  exact actualMeanResidualIdentity _ hpos O _

theorem actual_mixed_rare_residual_identity
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)
    (S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)
    (hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)
    (hf:∀a p x,x∈S→∀r,HasDerivAt (fun t=>(F p (curve a x t)).f r)
      ((F (a::p) x).f r) 0)
    (l:List M)(x:X)(hx:x∈S):
    mixedMeanResidual w (fun p=>F p x) O l=mixedRareResidual w (fun p=>F p x) O l:=by
  induction l generalizing x with
  | nil=>exact mixedRareResidual_empty w (fun p=>F p x) O (hpos x hx)
  | cons a l ih=>
    funext j
    let FF:=fun p t=>F p (curve a x t)
    have hL':∀p r i,HasDerivAt (fun t=>(FF p t).L r i) ((FF (a::p) 0).L r i) 0:=by
      intro p r i
      simpa [FF,hzero a x] using hL a p x hx r i
    have hf':∀p r,HasDerivAt (fun t=>(FF p t).f r) ((FF (a::p) 0).f r) 0:=by
      intro p r
      simpa [FF,hzero a x] using hf a p x hx r
    have hp:∀ᶠt in 𝓝 0,(fullSelectedGram w (FF [] t)).PosDef:=
      (hstay a x hx).mono fun t ht=>hpos _ ht
    have hLeft:=mixedMeanResidual_curve w FF O a 0 l hL' hf' hp j
    have hRight:=mixedRareResidual_curve w FF O a 0 l hL' hf' hp j
    have he:(fun t=>mixedMeanResidual w (fun p=>FF p t) O l j)=ᶠ[𝓝 0]
      (fun t=>mixedRareResidual w (fun p=>FF p t) O l j):=
      (hstay a x hx).mono fun t ht=>congrFun (ih (curve a x t) ht) j
    simpa [FF,hzero a x] using hLeft.unique (hRight.congr_of_eventuallyEq he)

end XuGap.OriginalActualMixedMeanRare432
#print axioms XuGap.OriginalActualMixedMeanRare432.fullInverseMixed_empty
#print axioms XuGap.OriginalActualMixedMeanRare432.fullInverseMixed_curve
#print axioms XuGap.OriginalActualMixedMeanRare432.mixedMean_empty
#print axioms XuGap.OriginalActualMixedMeanRare432.mixedMean_curve
#print axioms XuGap.OriginalActualMixedMeanRare432.mixedMeanResidual_curve
#print axioms XuGap.OriginalActualMixedMeanRare432.mixedRareResidual_curve
#print axioms XuGap.OriginalActualMixedMeanRare432.mixedRareResidual_empty
#print axioms XuGap.OriginalActualMixedMeanRare432.actual_mixed_rare_residual_identity
