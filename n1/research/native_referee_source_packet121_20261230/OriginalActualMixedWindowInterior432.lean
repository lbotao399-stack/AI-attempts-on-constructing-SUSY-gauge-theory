import OriginalActualMixedWindowExterior432
import Mathlib.Tactic
/-! Actual exterior defect interior zero at every fixed mixed order.
We use one physical chart and its true direction curves, never a
differentiated hard selector or independently asserted zero jet. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedWindowInterior432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedWindowExterior432
variable {M X:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

theorem actual_mixed_interior_zero
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)
    (S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)
    (hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)
    (l:List M)(i j:G)(hj:j∈O.patch i)(x:X)(hx:x∈S):
    mixedExteriorDefect w (fun p=>F p x) O u l j i=0:=by
  induction l generalizing x with
  | nil=>
    rw [mixedExteriorDefect_empty]
    exact actualWindowDefectInside _ (hpos x hx) O u hu i j hj
  | cons a l ih=>
    let FF:=fun p t=>F p (curve a x t)
    have hL':∀p r j,HasDerivAt (fun t=>(FF p t).L r j) ((FF (a::p) 0).L r j) 0:=by
      intro p r j
      simpa [FF,hzero a x] using hL a p x hx r j
    have hp:∀ᶠt in 𝓝 0,(fullSelectedGram w (FF [] t)).PosDef:=
      (hstay a x hx).mono fun t ht=>hpos (curve a x t) ht
    have hd:=mixedExteriorDefect_curve w FF O u 0 hu a l hL' hp j i
    have he:∀ᶠt in 𝓝 0,mixedExteriorDefect w (fun p=>FF p t) O u l j i=0:=
      (hstay a x hx).mono fun t ht=>ih (curve a x t) ht
    have hconst:HasDerivAt (fun t=>mixedExteriorDefect w (fun p=>FF p t) O u l j i) 0 0:=
      (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq he
    simpa [FF,hzero a x] using hd.unique hconst

end XuGap.OriginalActualMixedWindowInterior432
#print axioms XuGap.OriginalActualMixedWindowInterior432.actual_mixed_interior_zero
