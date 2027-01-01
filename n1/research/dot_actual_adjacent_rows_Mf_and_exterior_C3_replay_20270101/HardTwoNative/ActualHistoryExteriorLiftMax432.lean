import ActualHistoryExteriorLiftNoMax432
import ActualHistoryAnalyticDivLocalCongr432

/-! Second case of literal actual max-axis recursion. Sorted signs,
actual active-axis masks, lower contraction square zero and exact
Div(q f)=f (including harmonic) give actual contraction. Analytic
line receipts are explicit for the genuine finite functions.
Source-only before replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set Filter
open scoped Topology
open scoped BigOperators

theorem actualHistExteriorContractSub432 (ε:ℤ)(d:ℕ)(u v:HistExteriorSymbol)
    (p:HistMomentum)(J:Finset (Fin 4)):
    histExteriorContract ε d (fun q I=>u q I-v q I) p J=
      histExteriorContract ε d u p J-histExteriorContract ε d v p J:=by
  simp_rw [actualHistExteriorContractCoeffRead432,mul_sub,Finset.sum_sub_distrib]

/-- Split exactly the newly admitted maximum-axis contraction. -/
theorem actualHistExteriorContractPrefixSplit432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (u:HistExteriorSymbol)(p:HistMomentum)(K:Finset (Fin 4))
    (hK:∀b∈K,b.val<d):
    let a:Fin 4:=⟨d,hd⟩
    histExteriorContract ε (d+1) u p K=histExteriorContract ε d u p K+
      (-1:ℂ)^K.card*histExteriorCoordinate432 ε a p*u p (insert a K):=by
  let a:Fin 4:=⟨d,hd⟩
  have ha:a∉K:=by intro h; exact (lt_irrefl d) (hK a h)
  have hfilter:K.filter (fun b=>b<a)=K:=Finset.filter_true_of_mem (fun b hb=>hK b hb)
  have hslot (b:Fin 4):actualHistExteriorContractCoeff432 ε (d+1) p K b*u p (insert b K)=
      actualHistExteriorContractCoeff432 ε d p K b*u p (insert b K)+
        if b=a then (-1:ℂ)^K.card*histExteriorCoordinate432 ε a p*u p (insert a K) else 0:=by
    by_cases hb:b=a
    · subst b
      have hal:a.val<d+1:=by change d<d+1; omega
      have hnal:¬a.val<d:=lt_irrefl d
      simp [actualHistExteriorContractCoeff432,hal,hnal,ha,hfilter,histExteriorCoordinate432]
    · have hbd:b.val≠d:=fun h=>hb (Fin.ext h)
      have hl:b.val<d+1 ↔ b.val<d:=by omega
      simp [actualHistExteriorContractCoeff432,hl,hb]
  dsimp only
  rw [actualHistExteriorContractCoeffRead432,actualHistExteriorContractCoeffRead432]
  simp_rw [hslot]
  simp [Finset.sum_add_distrib,a]

/-- Complete exact second-case row expression, before closure is used. -/
theorem actualHistExteriorLiftMaxRead432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (u:HistExteriorSymbol)(p:HistMomentum)(K:Finset (Fin 4))
    (hK:∀b∈K,b.val<d):
    let a:Fin 4:=⟨d,hd⟩
    let v0:=actualHistExteriorEvalLower432 ε d hd u
    let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
    histExteriorContract ε (d+1) (histExteriorLift ε (d+1) u) p (insert a K)=
      (-1:ℂ)^(K.card+1)*∑b:Fin 4,actualHistExteriorContractCoeff432 ε d p K b*
        histAnalyticDiv ε a (fun q=>F q (insert b K)) p:=by
  let a:Fin 4:=⟨d,hd⟩
  let v0:=actualHistExteriorEvalLower432 ε d hd u
  let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
  have ha:a∉K:=by intro h; exact (lt_irrefl d) (hK a h)
  have hslot (b:Fin 4):actualHistExteriorContractCoeff432 ε (d+1) p (insert a K) b*
      histExteriorLift ε (d+1) u p (insert b (insert a K))=
      (-1:ℂ)^(K.card+1)*(actualHistExteriorContractCoeff432 ε d p K b*
        histAnalyticDiv ε a (fun q=>F q (insert b K)) p):=by
    by_cases hb:b=a
    · subst b
      have hnal:¬a.val<d:=lt_irrefl d
      simp [actualHistExteriorContractCoeff432,hnal]
    · have hbd:b.val≠d:=fun h=>hb (Fin.ext h)
      have hl:b.val<d+1 ↔ b.val<d:=by omega
      by_cases hgood:b.val<d ∧ b∉K
      · have hba:b<a:=hgood.1
        have hnab:¬a<b:=not_lt_of_ge hba.le
        have hfilter:(insert a K).filter (fun j=>j<b)=K.filter (fun j=>j<b):=by
          simp [Finset.filter_insert,hnab]
        have h₁:a∉insert b K:=by simp [Finset.mem_insert,Ne.symm hb,ha]
        have hcard:(insert b K).card=K.card+1:=Finset.card_insert_of_notMem hgood.2
        have hv:histExteriorLift ε (d+1) u p (insert b (insert a K))=
            (-1:ℂ)^(K.card+1)*histAnalyticDiv ε a (fun q=>F q (insert b K)) p:=by
          rw [Finset.insert_comm b a, histExteriorLift]
          simp only [dif_pos hd]
          change (if a∈insert a (insert b K) then (-1:ℂ)^((insert a (insert b K)).erase a).card*
            histAnalyticDiv ε a (fun q=>F q ((insert a (insert b K)).erase a)) p
            else v0 p (insert a (insert b K)))=_
          rw [if_pos (Finset.mem_insert_self a (insert b K)),Finset.erase_insert h₁,hcard]
        rw [hv]
        simp [actualHistExteriorContractCoeff432,hl,hb,hgood.1,hgood.2,hfilter,Finset.mem_insert]
        ring
      · simp [actualHistExteriorContractCoeff432,hl,hb,hgood,Finset.mem_insert]
  change histExteriorContract ε (d+1) (histExteriorLift ε (d+1) u) p (insert a K) =
    (-1:ℂ)^(K.card+1)*∑b:Fin 4,actualHistExteriorContractCoeff432 ε d p K b*histAnalyticDiv ε a (fun q=>F q (insert b K)) p
  rw [actualHistExteriorContractCoeffRead432]
  simp_rw [hslot]
  rw [←Finset.mul_sum]

/-- Exact second-case contraction, using true closure of input u
on the relevant lower subset and literal compact line receipts. -/
theorem actualHistExteriorLiftMaxContract432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (d:ℕ)(hd:d<4)(u:HistExteriorSymbol)(p:HistMomentum)(K:Finset (Fin 4))
    (hK:∀b∈K,b.val<d)
    (hclose:∀t∈uIcc (0:ℝ) 1,∀ᶠ z in 𝓝 ((t:ℂ)*p (⟨d,hd⟩:Fin 4)),
      histExteriorContract ε (d+1) u (Function.update p (⟨d,hd⟩:Fin 4) z) K=0)
    (hStrip:|(p (⟨d,hd⟩:Fin 4)).re|<2*Real.pi)
    (hD:∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>u (Function.update p (⟨d,hd⟩:Fin 4) z) (insert (⟨d,hd⟩:Fin 4) K))
      ((t:ℂ)*p (⟨d,hd⟩:Fin 4)))
    (hC:ContinuousOn (fun t:ℝ=>histMomentumPartial
      (histExteriorCoordinateMul432 ε (⟨d,hd⟩:Fin 4) (fun q=>u q (insert (⟨d,hd⟩:Fin 4) K)))
      (⟨d,hd⟩:Fin 4) (histMomentumLine p (⟨d,hd⟩:Fin 4) t)) (uIcc 0 1))
    (hDContract:let a:Fin 4:=⟨d,hd⟩
      let v0:=actualHistExteriorEvalLower432 ε d hd u
      let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
      ∀b:Fin 4,∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
        (fun z:ℂ=>actualHistExteriorContractCoeff432 ε d
          (Function.update (histMomentumLine p a t) a z) K b*
          F (Function.update (histMomentumLine p a t) a z) (insert b K))
        (histMomentumLine p a t a))
    (hIContract:let a:Fin 4:=⟨d,hd⟩
      let v0:=actualHistExteriorEvalLower432 ε d hd u
      let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
      ∀b:Fin 4,IntervalIntegrable (fun t:ℝ=>histMomentumPartial
        (fun q=>actualHistExteriorContractCoeff432 ε d q K b*F q (insert b K))
        a (histMomentumLine p a t)) volume 0 1):
    histExteriorContract ε (d+1) (histExteriorLift ε (d+1) u) p (insert (⟨d,hd⟩:Fin 4) K)=
      u p (insert (⟨d,hd⟩:Fin 4) K):=by
  let a:Fin 4:=⟨d,hd⟩
  let v0:=actualHistExteriorEvalLower432 ε d hd u
  let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
  let c:ℂ:=(-1:ℂ)^(K.card+1)
  have hsign:c*c=1:=by unfold c; rw [←mul_pow]; simp
  have hLower (q:HistMomentum):histExteriorContract ε d F q K=histExteriorContract ε d u q K:=by
    unfold F
    rw [actualHistExteriorContractSub432,actualHistExteriorContractSquareZero432 ε d (by omega),sub_zero]
  have hClosure (q:HistMomentum)(h:histExteriorContract ε (d+1) u q K=0):
      histExteriorContract ε d u q K=
      c*histExteriorCoordinateMul432 ε a (fun q=>u q (insert a K)) q:=by
    rw [actualHistExteriorContractPrefixSplit432 ε d hd u q K hK] at h
    have he:histExteriorContract ε d u q K= -((-1:ℂ)^K.card*histExteriorCoordinate432 ε a q*u q (insert a K)):=by
      linear_combination h
    rw [he]
    unfold c histExteriorCoordinateMul432
    rw [pow_succ]
    ring
  rw [actualHistExteriorLiftMaxRead432 ε d hd u p K hK]
  dsimp only
  change c*(∑b:Fin 4,actualHistExteriorContractCoeff432 ε d p K b*
    histAnalyticDiv ε a (fun q=>F q (insert b K)) p)=_
  rw [←actualHistAnalyticDivLowerContract432 ε ε d a rfl F K p hDContract hIContract]
  have hf:∀t∈uIcc (0:ℝ) 1,
      (fun z:ℂ=>histExteriorContract ε d F (Function.update p a z) K) =ᶠ[𝓝 ((t:ℂ)*p a)]
      (fun z:ℂ=>c*histExteriorCoordinateMul432 ε a
        (fun q=>u q (insert a K)) (Function.update p a z)):=by
    intro t ht
    filter_upwards [hclose t ht] with z hz
    rw [hLower,hClosure _ hz]
  rw [actualHistAnalyticDivLocalCongr432 ε (fun q=>histExteriorContract ε d F q K) (fun q=>c*histExteriorCoordinateMul432 ε a (fun q=>u q (insert a K)) q) p a hf,actualHistAnalyticDivConstMul432,
    actualHistAnalyticDivQMul432 ε hε
    (fun q=>u q (insert a K)) p a hStrip hD hC,←mul_assoc,hsign,one_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorLiftMaxRead432
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorLiftMaxContract432
