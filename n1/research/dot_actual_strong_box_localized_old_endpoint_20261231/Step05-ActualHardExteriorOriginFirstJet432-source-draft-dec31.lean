import ActualHistoryExteriorLiftAnalyticClosure432
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Exact origin control for actual hard one-Bianchi lifts. A
tensor first jet vanishing implies the literal exterior lift's
value vanishes. In particular i_t Delta has zero first jets when
Delta(0)=0, and again i_t B when B(0)=0. No order heuristic. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory
open scoped BigOperators

def actualHistExteriorZeroFirstJet432 (u:HistExteriorSymbol):Prop:=
  ∀I a,histMomentumPartial (fun p=>u p I) a 0=0

theorem actualHardAnalyticDivOrigin432 (ε:ℤ)(a:Fin 4)(f:HistMomentum→ℂ):
    histAnalyticDiv ε a f 0=
      histMomentumPartial f a 0/((ε:ℂ)*Complex.I):=by
  unfold histAnalyticDiv histMomentumLine
  have h:(fun t:ℝ=>Function.update (0:HistMomentum) a ((t:ℂ)*(0:HistMomentum) a))=
      fun _=>0:=by funext t i;by_cases hi:i=a <;> simp [hi]
  rw [h]
  simp

theorem actualHardZeroFirstJetEval432 (u:HistExteriorSymbol)
    (hu:actualHistExteriorZeroFirstJet432 u)(a:Fin 4):
    actualHistExteriorZeroFirstJet432 (fun p I=>u (Function.update p a 0) I):=by
  intro I b
  unfold histMomentumPartial
  by_cases h:a=b
  · subst b
    have he:(fun z:ℂ=>u (Function.update (Function.update (0:HistMomentum) a z) a 0) I)=
        fun _=>u 0 I:=by funext z;congr 1;funext i;by_cases hi:i=a <;> simp [hi]
    rw [he,deriv_const]
  · have he:(fun z:ℂ=>u (Function.update (Function.update (0:HistMomentum) b z) a 0) I)=
        fun z=>u (Function.update (0:HistMomentum) b z) I:=by
      funext z;congr 1;funext i
      by_cases hi:i=a
      · subst i;simp [h]
      · simp [hi]
    rw [he]
    exact hu I b

theorem actualHardOriginCoordinateLineAnalytic432 (a:Fin 4):
    AnalyticAt ℂ (fun z:ℂ=>Function.update (0:HistMomentum) a z) 0:=by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases h:i=a
  · subst i;simpa using (analyticAt_id:AnalyticAt ℂ (fun z:ℂ=>z) 0)
  · simpa [Function.update_noteq h] using
      (analyticAt_const:AnalyticAt ℂ (fun _:ℂ=>(0:ℂ)) 0)

theorem actualHardExteriorContractOriginJet432
    (ε:ℤ)(d:ℕ)(D:Set HistMomentum)(h0:(0:HistMomentum)∈D)
    (v:HistExteriorSymbol)(hv:ActualHistExteriorAnalytic432 D v)
    (hz:∀I,v 0 I=0):
    actualHistExteriorZeroFirstJet432 (histExteriorContract ε d v):=by
  intro J a
  unfold histMomentumPartial histExteriorContract
  let term (b:Fin 4)(z:ℂ):ℂ:=
    if b.val<d ∧ b∉J then
      (-1:ℂ)^((J.filter (fun k=>k<b)).card)*
        (Complex.exp ((ε:ℂ)*Complex.I*(Function.update (0:HistMomentum) a z b))-1)*
        v (Function.update (0:HistMomentum) a z) (insert b J)
    else 0
  have ht:∀ b:Fin 4,HasDerivAt (term b) 0 0:=by
    intro b
    by_cases hb:b.val<d ∧ b∉J
    · by_cases he:b=a
      · subst b
        let f:ℂ→ℂ:=fun z=>Complex.exp ((ε:ℂ)*Complex.I*z)-1
        let g:ℂ→ℂ:=fun z=>v (Function.update (0:HistMomentum) a z) (insert a J)
        have hf:HasDerivAt f ((ε:ℂ)*Complex.I) 0:=by
          unfold f
          simpa using (((hasDerivAt_id (0:ℂ)).const_mul ((ε:ℂ)*Complex.I)).cexp.sub_const 1)
        have hgA:AnalyticAt ℂ g 0:=by
          exact (hv (insert a J) 0 h0).comp (actualHardOriginCoordinateLineAnalytic432 a)
        have hg:HasDerivAt g (deriv g 0) 0:=hgA.differentiableAt.hasDerivAt
        have hg0:g 0=0:=by simpa [g] using hz (insert a J)
        have hf0:f 0=0:=by simp [f]
        have heq:term a=fun z=>(-1:ℂ)^((J.filter (fun k=>k<a)).card)*(f z*g z):=by
          funext z;simp [term,hb,f,g,mul_assoc]
        rw [heq]
        simpa [hg0,hf0] using (hf.mul hg).const_mul ((-1:ℂ)^((J.filter (fun k=>k<a)).card))
      · have heq:term b=fun _=>0:=by
          funext z;simp [term,hb,Function.update_noteq he]
        rw [heq]
        exact hasDerivAt_const _ _
    · have heq:term b=fun _=>0:=by funext z;simp [term,hb]
      rw [heq]
      exact hasDerivAt_const _ _
  have hh:HasDerivAt (fun z:ℂ=>∑b:Fin 4,term b z) (∑_b:Fin 4,(0:ℂ)) 0:=
    HasDerivAt.sum (fun b _=>ht b)
  simpa [term] using hh.deriv

theorem actualHardExteriorLiftOriginZero432
    (ε:ℤ)(hε:ε=1 ∨ ε= -1)(D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (h0:(0:HistMomentum)∈D)(d:ℕ)(u:HistExteriorSymbol)
    (hu:ActualHistExteriorAnalytic432 D u)(hj:actualHistExteriorZeroFirstJet432 u):
    ∀I,histExteriorLift ε d u 0 I=0:=by
  induction d generalizing u with
  | zero=>intro I;rfl
  | succ d ih=>
    by_cases hd:d<4
    · let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun p I=>u (Function.update p a 0) I
      let v0:=histExteriorLift ε d u0
      have hu0:ActualHistExteriorAnalytic432 D u0:=
        actualHistoryExteriorEvalAnalytic432 D hDom u hu a
      have hv0:ActualHistExteriorAnalytic432 D v0:=
        actualHistoryExteriorLiftAnalytic432 ε hε D hDom d u0 hu0
      have hz:∀I,v0 0 I=0:=ih u0 hu0 (actualHardZeroFirstJetEval432 u hj a)
      have hcv:=actualHardExteriorContractOriginJet432 ε d D h0 v0 hv0 hz
      intro I
      rw [histExteriorLift,dif_pos hd]
      change (if a∈I then _ else v0 0 I)=0
      by_cases hi:a∈I
      · rw [if_pos hi,actualHardAnalyticDivOrigin432]
        have hr:histMomentumPartial (fun p=>u p (I.erase a)-
            histExteriorContract ε d v0 p (I.erase a)) a 0=0:=by
          unfold histMomentumPartial
          have huA:AnalyticAt ℂ (fun z:ℂ=>u (Function.update (0:HistMomentum) a z)
            (I.erase a)) 0:=(hu _ 0 h0).comp (actualHardOriginCoordinateLineAnalytic432 a)
          have hcA:AnalyticAt ℂ (fun z:ℂ=>histExteriorContract ε d v0
            (Function.update (0:HistMomentum) a z) (I.erase a)) 0:=
              ((actualHistoryExteriorContractAnalytic432 ε d D v0 hv0) _ 0 h0).comp
                (actualHardOriginCoordinateLineAnalytic432 a)
          rw [deriv_sub huA.differentiableAt hcA.differentiableAt]
          exact sub_eq_zero.mpr ((hj (I.erase a) a).trans (hcv (I.erase a) a).symm)
        rw [hr,zero_div,mul_zero]
      · rw [if_neg hi,hz]
    · intro I;rw [histExteriorLift,dif_neg hd]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardExteriorLiftOriginZero432
