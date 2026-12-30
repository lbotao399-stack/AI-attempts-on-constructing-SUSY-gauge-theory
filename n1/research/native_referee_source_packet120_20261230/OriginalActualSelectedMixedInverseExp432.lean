import OriginalActualInverseOrderConstant432
import OriginalActualPhysicalWindowExponentialBind432
import Mathlib.Tactic
/-! Original (10.21) actual selected principal inverse all fixed
orders: full selected affine Gram, true derivative marks only through
the demanded order, native four-dimensional shell, t/(1+u)^2 and
constant independent of volume and physical labels. -/
noncomputable section
namespace XuGap.OriginalActualSelectedMixedInverseExp432
open Matrix
open scoped BigOperators
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualPrincipalPathPower851 ActualNativeInverseShell851
 OriginalActualMixedPhysicalRows432 OriginalActualSelectedMixedInverse432
 OriginalActualInverseMixedExpBudget432 OriginalActualInverseOrderConstant432
 OriginalActualPhysicalWindowExponentialBind432
variable {M:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

theorem actual_selected_mixed_inverse_exp
    {n:ℕ}[NeZero n]
    (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(u:ℝ)(i:G)
    (d:G→G→ℝ)(o:G)(P:ℕ)(ρ B K t L b:ℝ)(l:List M)(hl:l≠[])
    (anchor:G→ActualNativeFaceSelectorBall851.Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))
    (hmetric:∀x y,(ActualNativeFaceSelectorBall851.nativeSupDist (anchor x) (anchor y):ℝ)≤L*d x y+b)
    (hρ:0<ρ)(hL:0<L)(hB:0≤B)(hK:0≤K)(ht:0≤t)(ht1:t≤1)(hu:0≤u)
    (hd:∀x y,0≤d x y)(hdiag:∀x,d x x=0)(htri:∀x y z,d x z≤d x y+d y z)
    (hD:∀p,p≠[]→p.length≤l.length→∀x,∑y:G,weightAbs d (((l.length:ℝ)+2)*ρ)
       (mixedGram w F p) x y≤(K*t)*((1+d o x)^P)^p.length)
    (hQ:∀j k:O.patch i, |(actualLocalGram (fullSelectedGram w (F [])) O u i)⁻¹ j k|≤
       B/(1+u)*Real.exp (-((l.length:ℝ)+2)*ρ*d j.val k.val))
    (x y:O.patch i):
    |actualLocalInverseWords w F O u i l x y|≤
      fixedOrderConstant B K ((P.factorial:ℝ)/ρ^P*Real.exp ρ)
        (Real.exp (ρ*b/L)*nativeShellConstant (ρ/L)) l.length*
      (t/(1+u)^2*((1+d o x.val)^P)^l.length*Real.exp (-ρ*d x.val y.val)):=by
  let τ:=fun x:O.patch i=>(1+d o x.val)^P
  let q:=fun x y:O.patch i=>d x.val y.val
  let T:=((P.factorial:ℝ)/ρ^P*Real.exp ρ)
  let S:=Real.exp (ρ*b/L)*nativeShellConstant (ρ/L)
  have htau:∀x,0≤τ x:=fun x=>pow_nonneg (by linarith [hd o x.val]) _
  have hs:∀x:G,∑y:G,Real.exp (-ρ*d x y)≤S:=fun x=>
    actualNativeMetricShell anchor orient hinj d ρ L b hρ hL hmetric x
  have hS:0≤S:=(Finset.sum_nonneg fun y _=>Real.exp_nonneg _).trans (hs o)
  have hA:∀p,p≠[]→p.length≤l.length→∀x y:O.patch i,
       |actualLocalPrecisionJet w F O u i p x y|≤K*t*τ x^p.length*
         Real.exp (-((l.length:ℝ)+2)*ρ*q x y):=by
    intro p hp hlen x y
    have h:=actual_weightRow_to_entry (mixedGram w F p) d (fun x=>((1+d o x)^P)^p.length)
      (((l.length:ℝ)+2)*ρ) (K*t) (by simpa [pow_mul] using hD p hp hlen) x.val y.val
    unfold actualLocalPrecisionJet
    simp only [hp,if_false,add_zero]
    simpa only [τ,q,neg_mul] using h
  have hb:=actual_full_mixed_inverse_exponential (actualLocalPrecisionJet w F O u i)
    ((actualLocalGram (fullSelectedGram w (F [])) O u i)⁻¹) q τ
    ρ B K t T S u l hl hρ.le hB hK ht ht1 (by dsimp [T];positivity) hS hu htau
    (fun x y=>hd x.val y.val) (fun x=>hdiag x.val)
    (fun x y=>actual_tau_exp d o ρ P hρ hd (fun a b=>htri o a b) x.val y.val)
    (fun x y z=>htri x.val y.val z.val) hA hQ
    (fun x=>actual_patch_shell O d ρ S hs i x) x y
  rw [actual_inverse_constant_order_only] at hb
  exact hb

end XuGap.OriginalActualSelectedMixedInverseExp432
#print axioms XuGap.OriginalActualSelectedMixedInverseExp432.actual_selected_mixed_inverse_exp
