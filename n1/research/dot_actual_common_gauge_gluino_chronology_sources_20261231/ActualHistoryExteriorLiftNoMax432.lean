import ActualHistoryExteriorLiftDegree432
import ActualHistoryAnalyticDivIndependent432

/-! First case of the literal actual recursion: a target subset
contains only lower axes, not the newly inserted maximum axis.
Exact scalar mask split and true q·Div evaluation, no replacement lift.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set
open scoped BigOperators

def actualHistExteriorEvalLower432 (ε:ℤ)(d:ℕ)(hd:d<4)(u:HistExteriorSymbol):HistExteriorSymbol:=
  histExteriorLift ε d (fun p J=>u (Function.update p (⟨d,hd⟩:Fin 4) 0) J)

theorem actualHistExteriorLiftNoMaxRead432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (u:HistExteriorSymbol)(p:HistMomentum)(J:Finset (Fin 4))
    (hJ:∀b∈J,b.val<d):
    let a:Fin 4:=⟨d,hd⟩
    let v0:=actualHistExteriorEvalLower432 ε d hd u
    histExteriorContract ε (d+1) (histExteriorLift ε (d+1) u) p J=
      histExteriorContract ε d v0 p J+histExteriorCoordinate432 ε a p*
        histAnalyticDiv ε a (fun q=>u q J-histExteriorContract ε d v0 q J) p:=by
  let a:Fin 4:=⟨d,hd⟩
  let v0:=actualHistExteriorEvalLower432 ε d hd u
  let f:HistMomentum→ℂ:=fun q=>u q J-histExteriorContract ε d v0 q J
  have ha:a∉J:=by intro h; have :=hJ a h; exact (lt_irrefl d) this
  have hfilter:J.filter (fun b=>b<a)=J:=
    Finset.filter_true_of_mem (fun b hb=>hJ b hb)
  have hsign:(-1:ℂ)^J.card*(-1:ℂ)^J.card=1:=by rw [←mul_pow]; simp
  have hslot (b:Fin 4):actualHistExteriorContractCoeff432 ε (d+1) p J b*
      histExteriorLift ε (d+1) u p (insert b J)=
      actualHistExteriorContractCoeff432 ε d p J b*v0 p (insert b J)+
        (if b=a then histExteriorCoordinate432 ε a p*histAnalyticDiv ε a f p else 0):=by
    by_cases hb:b=a
    · subst b
      unfold actualHistExteriorContractCoeff432
      have hal:a.val<d+1:=by change d<d+1; omega
      have hnal:¬a.val<d:=lt_irrefl d
      simp only [hal,ha,true_and,if_true,hfilter,hnal,false_and,if_false,zero_mul,zero_add]
      have hv:histExteriorLift ε (d+1) u p (insert a J)=
          (-1:ℂ)^J.card*histAnalyticDiv ε a f p:=by
        rw [histExteriorLift]
        simp only [dif_pos hd]
        change (if a∈insert a J then (-1:ℂ)^((insert a J).erase a).card*
          histAnalyticDiv ε a (fun q=>u q ((insert a J).erase a)-
            histExteriorContract ε d v0 q ((insert a J).erase a)) p
          else v0 p (insert a J))=_
        rw [if_pos (Finset.mem_insert_self a J),Finset.erase_insert ha]
      rw [hv]
      unfold histExteriorCoordinate432
      calc
        _=((-1:ℂ)^J.card*(-1:ℂ)^J.card)*
            (Complex.exp ((ε:ℂ)*Complex.I*p a)-1)*histAnalyticDiv ε a f p:=by ring
        _=_:=by rw [hsign,one_mul]
    · have hbd:b.val≠d:=fun h=>hb (Fin.ext h)
      have hl:b.val<d+1 ↔ b.val<d:=by omega
      have hnot:a∉insert b J:=by simp [Finset.mem_insert,Ne.symm hb,ha]
      have hv:histExteriorLift ε (d+1) u p (insert b J)=v0 p (insert b J):=by
        rw [histExteriorLift]
        simp only [dif_pos hd]
        change (if a∈insert b J then _ else v0 p (insert b J))=_
        rw [if_neg hnot]
      rw [hv]
      simp [actualHistExteriorContractCoeff432,hl,hb]
  dsimp only
  rw [actualHistExteriorContractCoeffRead432,actualHistExteriorContractCoeffRead432]
  simp_rw [hslot]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_pos trivial]

/-- First-case exact contraction with the genuine lower-evaluation
receipt, e.g. from recursive induction on the closed eval source. -/
theorem actualHistExteriorLiftNoMaxContract432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (d:ℕ)(hd:d<4)(u:HistExteriorSymbol)(p:HistMomentum)(J:Finset (Fin 4))
    (hJ:∀b∈J,b.val<d)
    (hStrip:|(p (⟨d,hd⟩:Fin 4)).re|<2*Real.pi)
    (hlower0:histExteriorContract ε d (actualHistExteriorEvalLower432 ε d hd u)
      (Function.update p (⟨d,hd⟩:Fin 4) 0) J=
      u (Function.update p (⟨d,hd⟩:Fin 4) 0) J)
    (hD:∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>u (Function.update p (⟨d,hd⟩:Fin 4) z) J-
        histExteriorContract ε d (actualHistExteriorEvalLower432 ε d hd u)
          (Function.update p (⟨d,hd⟩:Fin 4) z) J) ((t:ℂ)*p (⟨d,hd⟩:Fin 4)))
    (hC:ContinuousOn (fun t:ℝ=>histMomentumPartial
      (fun q=>u q J-histExteriorContract ε d (actualHistExteriorEvalLower432 ε d hd u) q J)
      (⟨d,hd⟩:Fin 4) (histMomentumLine p (⟨d,hd⟩:Fin 4) t)) (uIcc 0 1)):
    histExteriorContract ε (d+1) (histExteriorLift ε (d+1) u) p J=u p J:=by
  rw [actualHistExteriorLiftNoMaxRead432 ε d hd u p J hJ]
  dsimp only
  unfold histExteriorCoordinate432
  rw [actualHistAnalyticDivOnStrip432 ε hε _ p (⟨d,hd⟩:Fin 4) hStrip hD hC]
  rw [hlower0,sub_self,sub_zero]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorLiftNoMaxRead432
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorLiftNoMaxContract432
