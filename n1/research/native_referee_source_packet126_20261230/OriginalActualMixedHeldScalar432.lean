import OriginalActualMixedProducts432
import OriginalActualHeldInverseQuadraticScore432
import OriginalActualOrderedInverseWords432
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
/-! Complete ordered trace, quadratic and literal scalar reciprocal
calculus for the same selected held log score. Scalar reciprocity of
each actual Haar Jacobian uses the same inverse word construction. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedHeldScalar432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedProducts432 OriginalActualOrderedInverseWords432
 OriginalActualHeldInverseQuadraticScore432
variable {M:Type*}{I:Type}[Fintype I][DecidableEq I]

def mixedDot (A B:List M→I→ℝ)(l:List M):ℝ:=
  ∑ i:I,splitSum (fun p q=>A p i*B q i) (splitMarks l)

def mixedQform (Q:List M→Matrix I I ℝ)(Z:List M→I→ℝ)(l:List M):ℝ:=
  mixedDot Z (mixedMatVec Q Z) l

omit [DecidableEq I] in
theorem mixedDot_empty (A B:List M→I→ℝ):
    mixedDot A B []=∑i:I,A [] i*B [] i:=by
  simp [mixedDot,splitMarks,splitSum]

omit [DecidableEq I] in
theorem mixedQform_empty (Q:List M→Matrix I I ℝ)(Z:List M→I→ℝ):
    mixedQform Q Z []=qform (Q []) (Z []):=by
  unfold mixedQform
  rw [mixedDot_empty,mixedMatVec_empty,qform]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

omit [DecidableEq I] in
theorem mixedDot_curve (A B:List M→ℝ→I→ℝ)(a:M)(s:ℝ)(l:List M)
    (hA:∀p i,HasDerivAt (fun t=>A p t i) (A (a::p) s i) s)
    (hB:∀p i,HasDerivAt (fun t=>B p t i) (B (a::p) s i) s):
    HasDerivAt (fun t=>mixedDot (fun p=>A p t) (fun p=>B p t) l)
      (mixedDot (fun p=>A p s) (fun p=>B p s) (a::l)) s:=by
  unfold mixedDot
  simp only [splitMarks,splitSum_cons_mark]
  apply HasDerivAt.fun_sum
  intro i _
  exact splitSum_curve (fun p t=>A p t i) (fun p t=>B p t i) a s
    (splitMarks l) (fun p _=>hA p.1 i) (fun p _=>hB p.2 i)

omit [DecidableEq I] in
theorem mixedQform_curve (Q:List M→ℝ→Matrix I I ℝ)(Z:List M→ℝ→I→ℝ)(a:M)(s:ℝ)(l:List M)
    (hQ:∀p i j,HasDerivAt (fun t=>Q p t i j) (Q (a::p) s i j) s)
    (hZ:∀p i,HasDerivAt (fun t=>Z p t i) (Z (a::p) s i) s):
    HasDerivAt (fun t=>mixedQform (fun p=>Q p t) (fun p=>Z p t) l)
      (mixedQform (fun p=>Q p s) (fun p=>Z p s) (a::l)) s:=
  mixedDot_curve Z (fun p t=>mixedMatVec (fun k=>Q k t) (fun k=>Z k t) p) a s l hZ
    (fun p i=>mixedMatVec_curve Q Z a s p hQ hZ i)

omit [DecidableEq I] in
theorem mixedTrace_curve (Q C:List M→ℝ→Matrix I I ℝ)(a:M)(s:ℝ)(l:List M)
    (hQ:∀p i j,HasDerivAt (fun t=>Q p t i j) (Q (a::p) s i j) s)
    (hC:∀p i j,HasDerivAt (fun t=>C p t i j) (C (a::p) s i j) s):
    HasDerivAt (fun t=>Matrix.trace (mixedMatProd (fun p=>Q p t) (fun p=>C p t) l))
      (Matrix.trace (mixedMatProd (fun p=>Q p s) (fun p=>C p s) (a::l))) s:=by
  unfold Matrix.trace
  apply HasDerivAt.fun_sum
  intro i _
  exact mixedMatProd_curve Q C a s l hQ hC i i

def scalarMatrix (a:ℝ):Matrix Unit Unit ℝ:=fun _ _=>a

def mixedScalarInv (j:List M→ℝ)(l:List M):ℝ:=
  wordSum (fun p=>scalarMatrix (j p)) (scalarMatrix ((j [])⁻¹)) (inverseWords l) () ()

omit [Fintype I] [DecidableEq I] in
theorem mixedScalarInv_empty (j:List M→ℝ):
    mixedScalarInv j []=(j [])⁻¹:=by
  simp [mixedScalarInv,scalarMatrix,inverseWords,wordSum,signed,evalWord,evalPiece]

omit [Fintype I] [DecidableEq I] in
theorem mixedScalarInv_curve (j:List M→ℝ→ℝ)(a:M)(s:ℝ)(l:List M)
    (hj:∀p,HasDerivAt (j p) (j (a::p) s) s)(h0:j [] s≠0):
    HasDerivAt (fun t=>mixedScalarInv (fun p=>j p t) l)
      (mixedScalarInv (fun p=>j p s) (a::l)) s:=by
  let A:=fun p t=>scalarMatrix (j p t)
  let Q:=fun t=>scalarMatrix ((j [] t)⁻¹)
  have hA:∀p i k,HasDerivAt (fun t=>A p t i k) (A (a::p) s i k) s:=fun p i k=>hj p
  have hQ:∀i k,HasDerivAt (fun t=>Q t i k) ((-(Q s*A [a] s*Q s)) i k) s:=by
    intro i k
    have h:HasDerivAt (fun t=>(j [] t)⁻¹) (-(j [a] s)/(j [] s)^2) s:=
      (hj []).inv h0
    change HasDerivAt (fun t=>(j [] t)⁻¹) _ s
    convert h using 1
    simp [A,Q,scalarMatrix,Matrix.mul_apply]
    field_simp
  exact actual_repeated_inverse_curve A Q a s l hA hQ () ()

end XuGap.OriginalActualMixedHeldScalar432
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedDot_empty
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedQform_empty
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedDot_curve
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedQform_curve
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedTrace_curve
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedScalarInv_empty
#print axioms XuGap.OriginalActualMixedHeldScalar432.mixedScalarInv_curve
