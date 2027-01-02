import OriginalActualMixedMeanRare432
import ActualOldNativeSelectedCovarianceUnified432
import Mathlib.Tactic
/-! Actual mixed covariance correction (10.20). The physical window
error identity survives every actual ordered directional derivative. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedCovarianceRare432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 OriginalActualMixedPhysicalRows432
 OriginalActualMixedWindowExterior432 OriginalActualMixedProducts432 OriginalActualMixedMeanRare432
variable {M X:Type*}
-- original Rows use Type 0
variable {I0 G0 R0:Type} [Fintype G0] [DecidableEq G0] [Fintype R0]

def mixedCov (w:Windows I0 G0)(F:List M→Rows G0 R0)(O:NativeWindowRoster G0)(l:List M):Matrix G0 G0 ℝ:=
  (1/2:ℝ)•(mixedWindowColumn w F O 0 l+(mixedWindowColumn w F O 0 l)ᵀ)

omit [Fintype G0] in
theorem mixedCov_empty (w:Windows I0 G0)(F:List M→Rows G0 R0)(O:NativeWindowRoster G0):
    mixedCov w F O []=actualSymCovariance (fullSelectedGram w (F [])) O:=by
  rw [mixedCov,mixedWindowColumn_empty,actualSymCovariance]

omit [Fintype G0] in
theorem mixedCov_curve (w:Windows I0 G0)(F:List M→ℝ→Rows G0 R0)(O:NativeWindowRoster G0)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(i j:G0):
    HasDerivAt (fun t=>mixedCov w (fun p=>F p t) O l i j)
      (mixedCov w (fun p=>F p s) O (a::l) i j) s:=by
  change HasDerivAt (fun t=>(1/2:ℝ)*(mixedWindowColumn w (fun p=>F p t) O 0 l i j+
    mixedWindowColumn w (fun p=>F p t) O 0 l j i))
    ((1/2:ℝ)*(mixedWindowColumn w (fun p=>F p s) O 0 (a::l) i j+
      mixedWindowColumn w (fun p=>F p s) O 0 (a::l) j i)) s
  exact ((mixedWindowColumn_curve w F O 0 s (by norm_num) a l hL hpos i j).add
    (mixedWindowColumn_curve w F O 0 s (by norm_num) a l hL hpos j i)).const_mul _

theorem actual_mixed_window_error_identity
    (w:Windows I0 G0)(F:List M→X→Rows G0 R0)(O:NativeWindowRoster G0)
    (S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)
    (l:List M)(x:X)(hx:x∈S):
    mixedWindowColumn w (fun p=>F p x) O 0 l-fullInverseMixed w (fun p=>F p x) l=
      mixedMatProd (fullInverseMixed w (fun p=>F p x))
        (mixedExteriorDefect w (fun p=>F p x) O 0) l:=by
  induction l generalizing x with
  | nil=>
    rw [mixedWindowColumn_empty,fullInverseMixed_empty,mixedMatProd_empty,fullInverseMixed_empty,mixedExteriorDefect_empty]
    exact (actualWindowErrorIdentity _ (hpos x hx) O).symm
  | cons a l ih=>
    ext i j
    let FF:=fun p t=>F p (curve a x t)
    have hL':∀p r k,HasDerivAt (fun t=>(FF p t).L r k) ((FF (a::p) 0).L r k) 0:=by
      intro p r k
      simpa [FF,hzero a x] using hL a p x hx r k
    have hp:∀ᶠt in 𝓝 0,(fullSelectedGram w (FF [] t)).PosDef:=
      (hstay a x hx).mono fun t ht=>hpos _ ht
    have hLeft:=(mixedWindowColumn_curve w FF O 0 0 (by norm_num) a l hL' hp i j).sub
      (fullInverseMixed_curve w FF a 0 l hL' hp i j)
    have hRight:=mixedMatProd_curve (fun p t=>fullInverseMixed w (fun l=>FF l t) p)
      (fun p t=>mixedExteriorDefect w (fun l=>FF l t) O 0 p) a 0 l
      (fun p=>fullInverseMixed_curve w FF a 0 p hL' hp)
      (fun p=>mixedExteriorDefect_curve w FF O 0 0 (by norm_num) a p hL' hp) i j
    have he:(fun t=>mixedWindowColumn w (fun p=>FF p t) O 0 l i j-fullInverseMixed w (fun p=>FF p t) l i j)=ᶠ[𝓝 0]
      (fun t=>mixedMatProd (fullInverseMixed w (fun p=>FF p t)) (mixedExteriorDefect w (fun p=>FF p t) O 0) l i j):=
      (hstay a x hx).mono fun t ht=>congrArg (fun M:Matrix G0 G0 ℝ=>M i j) (ih (curve a x t) ht)
    simpa [FF,hzero a x] using hLeft.unique (hRight.congr_of_eventuallyEq he)

end XuGap.OriginalActualMixedCovarianceRare432
#print axioms XuGap.OriginalActualMixedCovarianceRare432.mixedCov_empty
#print axioms XuGap.OriginalActualMixedCovarianceRare432.mixedCov_curve
#print axioms XuGap.OriginalActualMixedCovarianceRare432.actual_mixed_window_error_identity
