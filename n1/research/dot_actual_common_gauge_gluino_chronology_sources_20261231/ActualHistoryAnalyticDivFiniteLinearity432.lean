import ActualHistoryAnalyticDivIndependent432
import ActualHistoryExteriorContractAlgebra432

/-! Actual finite linearity of the literal derivative/integral Div,
with real compact line derivative/integrability receipts. Pays the
second (max-axis included) case of the actual exterior recursion;
no arbitrary commutation of shared-p lifts asserted. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set
open scoped BigOperators

theorem actualHistAnalyticDivConstMul432 (ε:ℤ)(c:ℂ)(f:HistMomentum→ℂ)
    (p:HistMomentum)(a:Fin 4):
    histAnalyticDiv ε a (fun q=>c*f q) p=c*histAnalyticDiv ε a f p:=by
  have hpartial (t:ℝ):histMomentumPartial (fun q=>c*f q) a (histMomentumLine p a t)=
      c*histMomentumPartial f a (histMomentumLine p a t):=by
    unfold histMomentumPartial
    rw [deriv_const_mul_field]
  unfold histAnalyticDiv
  simp_rw [hpartial]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem actualHistAnalyticDivFinsetSum432 {I:Type} (r:Finset I)
    (ε:ℤ)(f:I→HistMomentum→ℂ)(p:HistMomentum)(a:Fin 4)
    (hd:∀i∈r,∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>f i (Function.update (histMomentumLine p a t) a z))
      (histMomentumLine p a t a))
    (hi:∀i∈r,IntervalIntegrable (fun t:ℝ=>histMomentumPartial (f i) a (histMomentumLine p a t))
      volume 0 1):
    histAnalyticDiv ε a (fun q=>∑i∈r,f i q) p=∑i∈r,histAnalyticDiv ε a (f i) p:=by
  have hpartial (t:ℝ)(ht:t∈uIcc (0:ℝ) 1):
      histMomentumPartial (fun q=>∑i∈r,f i q) a (histMomentumLine p a t)=
        ∑i∈r,histMomentumPartial (f i) a (histMomentumLine p a t):=by
    unfold histMomentumPartial
    exact deriv_fun_sum (fun i hi=>hd i hi t ht)
  unfold histAnalyticDiv
  rw [intervalIntegral.integral_congr hpartial,intervalIntegral.integral_finsetSum hi,Finset.sum_div]

/-- Literal cross-axis contraction commutation: the SAME actual
coordinate a is not among the lower active prefix b<d. This is not
commutation with a contraction on a shared arbitrary full group. -/
theorem actualHistAnalyticDivLowerContract432 (ε ε':ℤ)(d:ℕ)(a:Fin 4)
    (ha:a.val=d)(u:HistExteriorSymbol)(K:Finset (Fin 4))(p:HistMomentum)
    (hd:∀b:Fin 4,∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>actualHistExteriorContractCoeff432 ε' d
        (Function.update (histMomentumLine p a t) a z) K b*
        u (Function.update (histMomentumLine p a t) a z) (insert b K))
      (histMomentumLine p a t a))
    (hi:∀b:Fin 4,IntervalIntegrable (fun t:ℝ=>histMomentumPartial
      (fun q=>actualHistExteriorContractCoeff432 ε' d q K b*u q (insert b K))
      a (histMomentumLine p a t)) volume 0 1):
    histAnalyticDiv ε a (fun q=>histExteriorContract ε' d u q K) p=
      ∑b:Fin 4,actualHistExteriorContractCoeff432 ε' d p K b*
        histAnalyticDiv ε a (fun q=>u q (insert b K)) p:=by
  have he:(fun q=>histExteriorContract ε' d u q K)=fun q=>
      ∑b:Fin 4,actualHistExteriorContractCoeff432 ε' d q K b*u q (insert b K):=by
    funext q
    exact actualHistExteriorContractCoeffRead432 ε' d u q K
  rw [he,actualHistAnalyticDivFinsetSum432 Finset.univ ε
      (fun b q=>actualHistExteriorContractCoeff432 ε' d q K b*u q (insert b K)) p a
      (fun b _=>hd b) (fun b _=>hi b)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb:b.val<d ∧ b∉K
  · have hab:a≠b:=by intro h; subst b; exact (lt_irrefl d) (ha ▸ hb.1)
    let c:ℂ:=(-1:ℂ)^((K.filter (fun j=>j<b)).card)
    have hfun:(fun q=>actualHistExteriorContractCoeff432 ε' d q K b*u q (insert b K))=
        fun q=>c*histExteriorCoordinateMul432 ε' b (fun q=>u q (insert b K)) q:=by
      funext q
      simp [actualHistExteriorContractCoeff432,hb,c,histExteriorCoordinateMul432,
        histExteriorCoordinate432,mul_assoc]
    rw [hfun,actualHistAnalyticDivConstMul432,actualHistAnalyticDivOtherQ432 ε ε'
      (fun q=>u q (insert b K)) p a b hab]
    simp [actualHistExteriorContractCoeff432,hb,c,histExteriorCoordinate432,mul_assoc]
  · have hfun:(fun q=>actualHistExteriorContractCoeff432 ε' d q K b*u q (insert b K))=
        (fun _=>0):=by funext q; simp [actualHistExteriorContractCoeff432,hb]
    rw [hfun]
    simp [histAnalyticDiv,histMomentumPartial,actualHistExteriorContractCoeff432,hb]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivFinsetSum432
#print axioms Step17Source.Occupied.HardTwo.actualHistAnalyticDivLowerContract432
