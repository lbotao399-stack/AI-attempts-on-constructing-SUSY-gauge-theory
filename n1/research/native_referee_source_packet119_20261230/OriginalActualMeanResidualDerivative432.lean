import OriginalActualPhysicalWindowDefectJet432
import OriginalActualPhysicalWindowMeanJet432
import OriginalActualHeldInverseQuadraticScore432
import Mathlib.Tactic
/-! Exact derivative of the actual original mean residual (10.20).
Every term contains the original exterior defect or its derivative,
so no lost exponential margin is manufactured by absolute bounding
the two separately large affine summands. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMeanResidualDerivative432
open ActualPhysicalWindowResidual851 OriginalActualPhysicalWindowDefectJet432
 OriginalActualPhysicalWindowMeanJet432 ActualSelectedWindowMean851
 OriginalActualHeldDerivedInverse432 OriginalActualHeldInverseQuadraticScore432
variable {G:Type} [Fintype G] [DecidableEq G]
omit [DecidableEq G] in
theorem mulVec_curve (A:ℝ→Matrix G G ℝ) (D:Matrix G G ℝ)
    (v:ℝ→G→ℝ) (v':G→ℝ) (s:ℝ)
    (hA:∀x y,HasDerivAt (fun t=>A t x y) (D x y) s)
    (hv:∀x,HasDerivAt (fun t=>v t x) (v' x) s)(x:G):
    HasDerivAt (fun t=>(A t *ᵥ v t) x) ((D *ᵥ v s+A s *ᵥ v') x) s:=by
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun y _=>(hA x y).mul (hv y)

def actualMeanResidualJet (A D:Matrix G G ℝ) (O:NativeWindowRoster G) (j j':G→ℝ):G→ℝ:=
    D *ᵥ actualFullMean A O j + A *ᵥ actualMeanJet A D O j j' + j'

theorem actual_mean_residual_derivative_rare_identity (A:ℝ→Matrix G G ℝ) (D:Matrix G G ℝ)
    (v:ℝ→G→ℝ) (v':G→ℝ) (O:NativeWindowRoster G) (s:ℝ)
    (hA:∀x y,HasDerivAt (fun t=>A t x y) (D x y) s)
    (hv:∀x,HasDerivAt (fun t=>v t x) (v' x) s)
    (hpos:∀ᶠ t in 𝓝 s,(A t).PosDef)(x:G):
    actualMeanResidualJet (A s) D O (v s) v' x =
      -(((D*(actualDefect (A s) O 0)ᵀ + A s*(actualDefectJet (A s) D O 0)ᵀ)*
         (A s)⁻¹ + A s*(actualDefect (A s) O 0)ᵀ*(-((A s)⁻¹*D*(A s)⁻¹))) *ᵥ v s +
         (A s*(actualDefect (A s) O 0)ᵀ*(A s)⁻¹) *ᵥ v') x:=by
  let Q:=fun t=>(A t)⁻¹
  let Q':=-(Q s*D*Q s)
  let E:=fun t=>(actualDefect (A t) O 0)ᵀ
  let E':=(actualDefectJet (A s) D O 0)ᵀ
  let V:=fun t=>actualFullMean (A t) O (v t)
  let V':=actualMeanJet (A s) D O (v s) v'
  have hV:∀y,HasDerivAt (fun t=>V t y) (V' y) s:=
    fun y=>actual_mean_curve A D v v' O s hA hv hpos y
  have hleft:HasDerivAt (fun t=>(A t *ᵥ V t+v t) x)
      (actualMeanResidualJet (A s) D O (v s) v' x) s:=
    (mulVec_curve A D V V' s hA hV x).add (hv x)
  have hunit:IsUnit (A s).det:=(Matrix.isUnit_iff_isUnit_det _).mp hpos.self_of_nhds.isUnit
  have hQ:∀j k,HasDerivAt (fun t=>Q t j k) (Q' j k) s:=
    actual_inverse_entry_from_covariance hA (Matrix.mul_nonsing_inv _ hunit) (Matrix.nonsing_inv_mul _ hunit)
      (hpos.mono fun t ht=>Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit))
  have hE:∀j k,HasDerivAt (fun t=>E t j k) (E' j k) s:=
    fun j k=>actual_defect_curve A D O 0 s (by norm_num) hA hpos j k
  have hM:=matrix_mul_curve_entry (A:=A) (B:=E) hA hE
  have hN:=matrix_mul_curve_entry (A:=fun t=>A t*E t) (B:=Q) hM hQ
  have hright:HasDerivAt (fun t=>-((A t*E t*Q t)*ᵥ v t) x)
      (-(((D*E s+A s*E')*Q s+A s*E s*Q')*ᵥ v s+
        (A s*E s*Q s)*ᵥ v') x) s:=
    (mulVec_curve (fun t=>A t*E t*Q t) _ v v' s hN hv x).neg
  have he:(fun t=>(A t *ᵥ V t+v t) x)=ᶠ[𝓝 s](fun t=>-((A t*E t*Q t)*ᵥ v t) x):=
    hpos.mono fun t ht=>congrArg (fun z:G→ℝ=>z x) (actualMeanResidualIdentity (A t) ht O (v t))
  exact hleft.unique (hright.congr_of_eventuallyEq he)

end XuGap.OriginalActualMeanResidualDerivative432
#print axioms XuGap.OriginalActualMeanResidualDerivative432.mulVec_curve
#print axioms XuGap.OriginalActualMeanResidualDerivative432.actual_mean_residual_derivative_rare_identity
