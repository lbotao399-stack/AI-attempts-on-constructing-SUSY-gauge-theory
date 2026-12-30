import OriginalActualMixedSelectedHeld432
import OriginalActualMixedMeanRare432
import OriginalActualMixedCovDefect432
import OriginalActualMixedRatioEndpointTerms432
import OriginalActualMixedHeldRatio432
import Mathlib.Tactic
/-! Literal original linear mean-residual or quadratic E-path exponent
atom in the same selected held chart. Endpoints are actual read slots
and must match physical path endpoints, no geometry enlargement. -/
noncomputable section
open Matrix
namespace XuGap.OriginalActualSelectedRatioAtoms432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 OriginalActualMixedSelectedHeld432
 OriginalActualMixedMeanRare432 OriginalActualMixedCovDefect432
 OriginalActualMixedRatioChainWords432 OriginalActualMixedRatioEndpointTerms432
 OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedHeldRatio432
variable {M:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]
 [DecidableEq I]

inductive Atom (I G:Type)
| linear (i:I)
| quadratic (p:RatioPath G) (i j:I)

def Atom.aligned (w:Windows I G):Atom I G→Prop
| .linear _=>True
| .quadratic p i j=>w.loc i=p.root ∧ w.loc j=pathLast p

def exponent (β:ℂ)(w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z:I→ℝ)(A:Atom I G)(l:List M):ℂ:=
  let Z:=selectedHeldZMixed w F O J g a z
  match A with
  | .linear i=>
      -β*(g:ℂ)*(linearRatioMixed (fun u i=>mixedMeanResidual w F O u (w.loc i)) Z i l:ℝ)
  | .quadratic p i j=>
      β*(g:ℂ)^2/2*
        (splitSum (fun u v=>Z u i*splitSum
          (fun r t=>chainCoeff (mixedCovDefect w F O) (mixedGram w F) p r*Z t j)
          (splitMarks v)) (splitMarks l):ℝ)

theorem actual_linear_exponent_base (β:ℂ)(w:Windows I G)(F:List M→Rows G R)
    (O:NativeWindowRoster G)(J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z:I→ℝ)(i:I):
    exponent β w F O J g a z (.linear i) []=
      -β*g*(mixedMeanResidual w F O [] (w.loc i):ℝ)*(selectedHeldZMixed w F O J g a z [] i:ℝ):=by
  simp [exponent,linearRatioMixed,splitMarks,splitSum]
  ring

theorem actual_quadratic_exponent_base (β:ℂ)(w:Windows I G)(F:List M→Rows G R)
    (O:NativeWindowRoster G)(J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z:I→ℝ)
    (p:RatioPath G)(i j:I):
    exponent β w F O J g a z (.quadratic p i j) []=
      β*g^2/2*(selectedHeldZMixed w F O J g a z [] i:ℝ)*
      (chainCoeff (mixedCovDefect w F O) (mixedGram w F) p []:ℝ)*
      (selectedHeldZMixed w F O J g a z [] j:ℝ):=by
  simp [exponent,splitMarks,splitSum]
  ring

def actualAtomJet (β:ℂ)(w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z:I→ℝ)(A:Atom I G)(l:List M):ℂ:=
  ratioJet (exponent β w F O J g a z A) l

end XuGap.OriginalActualSelectedRatioAtoms432
#print axioms XuGap.OriginalActualSelectedRatioAtoms432.actual_linear_exponent_base
#print axioms XuGap.OriginalActualSelectedRatioAtoms432.actual_quadratic_exponent_base
