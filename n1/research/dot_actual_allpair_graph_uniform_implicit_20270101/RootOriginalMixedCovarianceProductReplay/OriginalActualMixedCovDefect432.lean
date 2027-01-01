import OriginalActualMixedCovarianceSym432
import Mathlib.Tactic
/-! The literal actual E=AC-I ratio defect and its derivative equality
to A(C-A^-1). This ties the ratio chain to the same physical window
exterior correction, not an independently declared rare matrix. -/
noncomputable section
open Matrix Filter Topology
namespace XuGap.OriginalActualMixedCovDefect432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedMeanRare432 OriginalActualMixedProducts432
 OriginalActualMixedCovarianceRare432 OriginalActualMixedCovarianceSym432
variable {M X:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def mixedCovDefect (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):Matrix G G ℝ:=
  mixedMatProd (mixedGram w F) (mixedCov w F O) l-(if l=[] then 1 else 0)

def mixedCovMinusInv (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):Matrix G G ℝ:=
  mixedCov w F O l-fullInverseMixed w F l

theorem mixedCovDefect_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(i j:G):
    HasDerivAt (fun t=>mixedCovDefect w (fun p=>F p t) O l i j)
      (mixedCovDefect w (fun p=>F p s) O (a::l) i j) s:=by
  have h:=mixedMatProd_curve (fun p t=>mixedGram w (fun k=>F k t) p)
      (fun p t=>mixedCov w (fun k=>F k t) O p) a s l
      (fun p=>actual_mixedGram_curve w F p a s hL)
      (fun p=>mixedCov_curve w F O a s p hL hpos) i j
  simpa [mixedCovDefect,Matrix.sub_apply] using h.sub_const ((if l=[] then (1:Matrix G G ℝ) else 0) i j)

theorem mixedCovMinusInv_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(i j:G):
    HasDerivAt (fun t=>mixedCovMinusInv w (fun p=>F p t) O l i j)
      (mixedCovMinusInv w (fun p=>F p s) O (a::l) i j) s:=
  (mixedCov_curve w F O a s l hL hpos i j).sub (fullInverseMixed_curve w F a s l hL hpos i j)

theorem actual_mixed_cov_defect_rare_identity
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)
    (S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)
    (l:List M)(x:X)(hx:x∈S):
    mixedCovDefect w (fun p=>F p x) O l=
        mixedMatProd (mixedGram w (fun p=>F p x)) (mixedCovMinusInv w (fun p=>F p x) O) l:=by
  induction l generalizing x with
  | nil=>
    rw [mixedCovDefect,if_pos rfl,mixedMatProd_empty,mixedMatProd_empty,mixedCovMinusInv,
      actual_mixedGram_empty,fullInverseMixed_empty,Matrix.mul_sub]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpos x hx).isUnit)]
  | cons a l ih=>
    ext i j
    let FF:=fun p t=>F p (curve a x t)
    have hL':∀p r k,HasDerivAt (fun t=>(FF p t).L r k) ((FF (a::p) 0).L r k) 0:=by
      intro p r k
      simpa [FF,hzero a x] using hL a p x hx r k
    have hp:∀ᶠt in 𝓝 0,(fullSelectedGram w (FF [] t)).PosDef:=
      (hstay a x hx).mono fun t ht=>hpos _ ht
    have hLeft:=mixedCovDefect_curve w FF O a 0 l hL' hp i j
    have hRight:=mixedMatProd_curve (fun p t=>mixedGram w (fun k=>FF k t) p)
      (fun p t=>mixedCovMinusInv w (fun k=>FF k t) O p) a 0 l
      (fun p=>actual_mixedGram_curve w FF p a 0 hL')
      (fun p=>mixedCovMinusInv_curve w FF O a 0 p hL' hp) i j
    have he:(fun t=>mixedCovDefect w (fun p=>FF p t) O l i j)=ᶠ[𝓝 0]
      (fun t=>mixedMatProd (mixedGram w (fun p=>FF p t)) (mixedCovMinusInv w (fun p=>FF p t) O) l i j):=
      (hstay a x hx).mono fun t ht=>congrArg (fun A:Matrix G G ℝ=>A i j) (ih (curve a x t) ht)
    simpa [FF,hzero a x] using hLeft.unique (hRight.congr_of_eventuallyEq he)

end XuGap.OriginalActualMixedCovDefect432
#print axioms XuGap.OriginalActualMixedCovDefect432.mixedCovDefect_curve
#print axioms XuGap.OriginalActualMixedCovDefect432.mixedCovMinusInv_curve
#print axioms XuGap.OriginalActualMixedCovDefect432.actual_mixed_cov_defect_rare_identity
