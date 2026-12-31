import OriginalActualMixedHeldScalar432
import OriginalActualHeldHaarScore432
import Mathlib.Tactic
/-! All-order ordered logarithmic score for the original selected
held density, with exact determinant, precision and Haar terms.
The inner derivative is designated b; every outer derivative
preserves its occurrence and its original order. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedHeldLog432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedProducts432
 OriginalActualMixedHeldScalar432 OriginalActualHeldInverseQuadraticScore432
 OriginalActualHeldDeterminantDerivative432 OriginalActualHeldHaarScore432
variable {M:Type*} {I H:Type} [Fintype I] [DecidableEq I] [Fintype H]

def logJet (α:ℂ)(C Q:List M→Matrix I I ℝ)(Z:List M→I→ℝ)
    (j:H→List M→ℝ)(p:List M)(b:M):ℂ:=
  (-1/2:ℂ)*(Matrix.trace (mixedMatProd Q (fun v=>C (v++[b])) p):ℝ)-
  α*(mixedQform Q Z (p++[b]):ℝ)-
  (∑ h:H,splitSum (fun u v=>mixedScalarInv (j h) u*j h (v++[b])) (splitMarks p):ℝ)

def fullHeldLog (α:ℂ)(C Q:ℝ→Matrix I I ℝ)(Z:ℝ→I→ℝ)(j:H→ℝ→ℝ)(t:ℝ):ℂ:=
  heldLogDensity α C Q Z t+(haarLog j t:ℂ)

theorem logJet_first (α:ℂ)(C Q:List M→ℝ→Matrix I I ℝ)(Z:List M→ℝ→I→ℝ)
    (j:H→List M→ℝ→ℝ)(b:M)(s:ℝ)
    (hC:∀u v,HasDerivAt (fun t=>C [] t u v) (C [b] s u v) s)
    (hQ:∀p u v,HasDerivAt (fun t=>Q p t u v) (Q (b::p) s u v) s)
    (hZ:∀p u,HasDerivAt (fun t=>Z p t u) (Z (b::p) s u) s)
    (hJ:∀h,HasDerivAt (j h []) (j h [b] s) s)
    (hpos:∀h,0<j h [] s)(hInv:C [] s*Q [] s=1)(hDet:(C [] s).det≠0):
    HasDerivAt (fullHeldLog α (C []) (Q []) (Z []) (fun h=>j h []))
      (logJet α (fun p=>C p s) (fun p=>Q p s) (fun p=>Z p s) (fun h p=>j h p s) [] b) s:=by
  have hd:HasDerivAt (fun t=>Real.log (C [] t).det)
      (Matrix.trace (Q [] s*C [b] s)) s:=by
    simpa [hDet] using (actual_det_score (C []) (Q [] s) (C [b] s) s hInv hC).log hDet
  have hq:=mixedQform_curve Q Z b s [] hQ hZ
  simp only [mixedQform_empty] at hq
  have hj:=haarLog_derivative hJ hpos
  have hprice:haarPrice (fun h=>j h []) (fun h=>j h [b] s) s=
      -(∑h:H,(j h [] s)⁻¹*j h [b] s):=by
    unfold haarPrice
    congr 1
    exact Finset.sum_congr rfl (fun h _=>by rw [div_eq_mul_inv,mul_comm])
  have hj' := hj.ofReal_comp
  rw [hprice,Complex.ofReal_neg] at hj'
  unfold fullHeldLog heldLogDensity logJet
  rw [mixedMatProd_empty]
  simp only [List.nil_append,splitMarks,splitSum,mixedScalarInv_empty,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have hfinal:=((hd.ofReal_comp.const_mul (-1/2:ℂ)).sub (hq.ofReal_comp.const_mul α)).add hj'
  convert hfinal using 1
  all_goals rfl

omit [DecidableEq I] in
theorem logJet_curve (α:ℂ)(C Q:List M→ℝ→Matrix I I ℝ)(Z:List M→ℝ→I→ℝ)
    (j:H→List M→ℝ→ℝ)(a b:M)(s:ℝ)(p:List M)
    (hC:∀l u v,HasDerivAt (fun t=>C l t u v) (C (a::l) s u v) s)
    (hQ:∀l u v,HasDerivAt (fun t=>Q l t u v) (Q (a::l) s u v) s)
    (hZ:∀l u,HasDerivAt (fun t=>Z l t u) (Z (a::l) s u) s)
    (hJ:∀h l,HasDerivAt (j h l) (j h (a::l) s) s)
    (hpos:∀h,0<j h [] s):
    HasDerivAt (fun t=>logJet α (fun l=>C l t) (fun l=>Q l t) (fun l=>Z l t) (fun h l=>j h l t) p b)
      (logJet α (fun l=>C l s) (fun l=>Q l s) (fun l=>Z l s) (fun h l=>j h l s) (a::p) b) s:=by
  have ht:=mixedTrace_curve Q (fun l=>C (l++[b])) a s p hQ
    (fun l u v=>hC (l++[b]) u v)
  have hq:=mixedQform_curve Q Z a s (p++[b]) hQ hZ
  have hj:HasDerivAt
      (fun t=>∑h:H,splitSum (fun u v=>mixedScalarInv (fun l=>j h l t) u*j h (v++[b]) t) (splitMarks p))
      (∑h:H,splitSum (fun u v=>mixedScalarInv (fun l=>j h l s) u*j h (v++[b]) s) (splitMarks (a::p))) s:=by
    apply HasDerivAt.fun_sum
    intro h _
    simp only [splitMarks,splitSum_cons_mark]
    exact splitSum_curve (fun l t=>mixedScalarInv (fun k=>j h k t) l) (fun l t=>j h (l++[b]) t) a s
      (splitMarks p) (fun uv _=>mixedScalarInv_curve (j h) a s uv.1 (hJ h) (hpos h).ne')
      (fun uv _=>hJ h (uv.2++[b]))
  exact ((ht.ofReal_comp.const_mul (-1/2:ℂ)).sub (hq.ofReal_comp.const_mul α)).sub hj.ofReal_comp

end XuGap.OriginalActualMixedHeldLog432
#print axioms XuGap.OriginalActualMixedHeldLog432.logJet_first
#print axioms XuGap.OriginalActualMixedHeldLog432.logJet_curve
