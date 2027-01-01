import ActualHistoryLocalBoxIdentity432
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Exact four-axis identity through one-dimensional complex
differentiability and open rectangles. No multivariate analytic
claim needed for the actual contour-root integral. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Complex
open scoped BigOperators Topology

theorem actualOldNativeComplexRectangleOpen432(a b w:ℝ):
    IsOpen (actualHistoryComplexRectangle432 a b w):=by
  have hEq:actualHistoryComplexRectangle432 a b w=
    Complex.reCLM ⁻¹' Set.Ioo a b∩Complex.imCLM ⁻¹' Set.Ioo (-w) w:=by
    ext z
    simp [actualHistoryComplexRectangle432,and_assoc]
  rw [hEq]
  exact (isOpen_Ioo.preimage Complex.reCLM.continuous).inter
    (isOpen_Ioo.preimage Complex.imCLM.continuous)

theorem actualOldNativeFourAxisDifferentiableIdentity432
    (f g:HistMomentum→ℂ)(a b:Fin 4→ℝ)(w:ℝ)
    (hab:∀i,a i<b i)(hw:0<w)
    (hf:∀p∈actualHistoryOpenRectBox432 a b w,DifferentiableAt ℂ f p)
    (hg:∀p∈actualHistoryOpenRectBox432 a b w,DifferentiableAt ℂ g p)
    (hReal:∀p∈actualHistoryOpenRectBox432 a b w,
      (∀i,(p i).im=0)→f p=g p):
    Set.EqOn f g (actualHistoryOpenRectBox432 a b w):=by
  classical
  have hS:∀S:Finset (Fin 4),∀p∈actualHistoryOpenRectBox432 a b w,
      f (actualHistoryPartialComplex432 S p)=g (actualHistoryPartialComplex432 S p):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>
      intro p hp
      apply hReal _ (actualHistoryPartialComplexMem432 a b w hw _ p hp)
      intro i
      simp [actualHistoryPartialComplex432]
    | @insert i S hi ih=>
      intro p hp
      let base:=actualHistoryPartialComplex432 S p
      let F:=fun t:ℂ=>f (Function.update base i t)
      let G:=fun t:ℂ=>g (Function.update base i t)
      have hbase:base∈actualHistoryOpenRectBox432 a b w:=
        actualHistoryPartialComplexMem432 a b w hw S p hp
      have hMem (t:ℂ)(ht:t∈actualHistoryComplexRectangle432 (a i) (b i) w):
          Function.update base i t∈actualHistoryOpenRectBox432 a b w:=by
        intro j
        by_cases hj:j=i
        · subst j; simpa using ht
        · simpa [Function.update_of_ne hj] using hbase j
      have hF:AnalyticOnNhd ℂ F (actualHistoryComplexRectangle432 (a i) (b i) w):=
        by
        apply DifferentiableOn.analyticOnNhd
        · intro t ht
          exact ((hf _ (hMem t ht)).comp t (actualHistoryUpdateAnalytic432 base i t).differentiableAt).differentiableWithinAt
        · exact actualOldNativeComplexRectangleOpen432 _ _ _
      have hG:AnalyticOnNhd ℂ G (actualHistoryComplexRectangle432 (a i) (b i) w):=
        by
        apply DifferentiableOn.analyticOnNhd
        · intro t ht
          exact ((hg _ (hMem t ht)).comp t (actualHistoryUpdateAnalytic432 base i t).differentiableAt).differentiableWithinAt
        · exact actualOldNativeComplexRectangleOpen432 _ _ _
      have hRealLine:∀x∈Set.Ioo (a i) (b i),F (x:ℂ)=G (x:ℂ):=by
        intro x hx
        let p':=Function.update p i (x:ℂ)
        have hp':p'∈actualHistoryOpenRectBox432 a b w:=by
          intro j
          by_cases hj:j=i
          · subst j
            simpa [p',actualHistoryComplexRectangle432,hw] using hx
          · simpa [p',Function.update_of_ne hj] using hp j
        have he:actualHistoryPartialComplex432 S p'=Function.update base i (x:ℂ):=by
          funext j
          by_cases hj:j=i
          · subst j; simp [p',base,actualHistoryPartialComplex432,hi]
          · simp [p',base,actualHistoryPartialComplex432,Function.update_of_ne hj,hj]
        simpa [F,G,he] using ih p' hp'
      have ht:=actualHistoryRectangleIdentity432 F G (a i) (b i) w (hab i) hw hF hG hRealLine
      have he:actualHistoryPartialComplex432 (insert i S) p=Function.update base i (p i):=by
        funext j
        by_cases hj:j=i
        · subst j; simp [base,actualHistoryPartialComplex432]
        · simp [base,actualHistoryPartialComplex432,Function.update_of_ne hj,hj]
      rw [he]
      exact ht (hp i)
  intro p hp
  have hu:actualHistoryPartialComplex432 Finset.univ p=p:=by
    funext i; simp [actualHistoryPartialComplex432]
  simpa only [hu] using hS Finset.univ p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFourAxisDifferentiableIdentity432
