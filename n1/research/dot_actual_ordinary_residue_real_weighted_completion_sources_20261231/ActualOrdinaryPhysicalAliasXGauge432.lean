import ActualOrdinaryPhysicalL0WeightedBound432

/-! Exact physical centred X gauge identity on the actual
universal alias fibre, not inferred from finite mesh determinant.
A stored gradient telescopes on every ordered path, the common
pair average cancels, and the same ordered sample is Qbox. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem actualPhysicalRouteGaugeTelescopes432 (k:HistMomentum)(u:ℂ)(route:List Step):
    actualPhysicalRouteWaveCoeff432 k (fun i=>-histQ k i*u) route=
      (1-(route.map (actualPhysicalStepPhase432 k)).prod)*u:=by
  induction route with
  | nil=>simp [actualPhysicalRouteWaveCoeff432]
  | cons s route ih=>
    rw [actualPhysicalRouteWaveCoeff432,ih,List.map_cons,List.prod_cons]
    have hs:actualPhysicalStepAmplitude432 k (fun i=>-histQ k i*u) s=
        (1-actualPhysicalStepPhase432 k s)*u:=by
      cases s with
      | inl i=>unfold actualPhysicalStepAmplitude432 actualPhysicalStepPhase432 histQ; ring
      | inr i=>
        unfold actualPhysicalStepAmplitude432 actualPhysicalStepPhase432 histQ
        have he:Complex.exp (-Complex.I*k i)*Complex.exp (Complex.I*k i)=1:=by
          rw [←Complex.exp_add]; simp
        linear_combination u*he
    rw [hs]
    ring

theorem actualPhysicalOrderedRouteGaugePhase432 (k:HistMomentum)(π:FrameOrder)(z:LiftVector):
    ((actualOrderedLiftRoute π z).map (actualPhysicalStepPhase432 k)).prod=
      Complex.exp (Complex.I*∑i:Fin 4,k i*(z i:ℂ)):=by
  unfold actualOrderedLiftRoute
  simp_rw [List.map_append,List.prod_append,actualPhysicalAxisRoutePhase432]
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [←π.sum_comp (fun i=>k i*(z i:ℂ))]
  simp [Fin.sum_univ_four]
  ring

def actualRectangleVertexPhase432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum)
    (i:ActualOrdinaryStationaryRectangle432 step):ℂ:=
  Complex.exp (Complex.I*∑j:Fin 4,k j*(actualOrdinaryStationaryRectangleLift432 step i j:ℂ))

theorem actualRectanglePairGaugeTelescopes432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum)
    (u:ℂ)(i:ActualOrdinaryStationaryRectangle432 step):
    actualPhysicalPairLaurent432 (actualOrdinaryStationaryRectangleLift432 step)
      k (fun j=>-histQ k j*u) i=
      (actualRectangleVertexPhase432 step k i-
        (1/(Fintype.card (ActualOrdinaryStationaryRectangle432 step):ℂ))*
          ∑j:ActualOrdinaryStationaryRectangle432 step,actualRectangleVertexPhase432 step k j)*u:=by
  unfold actualPhysicalPairLaurent432
  simp_rw [actualPhysicalRouteGaugeTelescopes432,actualPhysicalOrderedRouteGaugePhase432]
  have h (j:ActualOrdinaryStationaryRectangle432 step):
      Complex.exp (Complex.I*∑d:Fin 4,k d*(actualOrdinaryStationaryRectangleLift432 step i d:ℂ))*
      Complex.exp (Complex.I*∑d:Fin 4,k d*
        ((actualOrdinaryStationaryRectangleLift432 step j-actualOrdinaryStationaryRectangleLift432 step i) d:ℂ))=
        actualRectangleVertexPhase432 step k j:=by
    unfold actualRectangleVertexPhase432
    rw [←Complex.exp_add]
    congr 1
    simp_rw [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
    ring
  simp_rw [mul_sub,←mul_assoc,h]
  unfold actualRectangleVertexPhase432
  simp_rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum]
  field_simp <;> ring

theorem actualRectangleCenteredPairGauge432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l r:HistAlias step.L)(u:ℂ):
    let k:=histAliasMomentum step.L p l
    actualRectangleCenteredPairMode432 step k (fun i=>-histQ k i*u) r=
      (actualAliasPhysicalPhase432 step.L p l r-actualOrdinaryQuotientBox432 step p l)*u:=by
  dsimp only
  unfold actualRectangleCenteredPairMode432
  simp_rw [actualRectanglePairGaugeTelescopes432]
  have hR:actualRectangleVertexPhase432 step (histAliasMomentum step.L p l)
      (actualRectangleResidueMember432 step r)=actualAliasPhysicalPhase432 step.L p l r:=by
    unfold actualRectangleVertexPhase432 actualRectangleResidueMember432 actualAliasPhysicalPhase432
    rw [actualOrdinaryStationaryRectangleMemberLift432]
    rfl
  have hS:(1/(step.L:ℂ)^(4*step.J))*
      (∑d:ActualFirstVariableOffsetChoice step.L step.J,
        actualRectangleVertexPhase432 step (histAliasMomentum step.L p l) (actualStationarySampleMember432 step d))=
      actualOrdinaryQuotientBox432 step p l:=by
    unfold actualRectangleVertexPhase432 actualOrdinaryQuotientBox432
    simp_rw [actualStationarySampleMemberLift432]
    exact actualPhysicalOrderedBoxMean432 step.L step.J step.hL _
  rw [hR]
  simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]
  have hcard:Fintype.card (ActualFirstVariableOffsetChoice step.L step.J)=step.L^(4*step.J):=by
    simp [ActualFirstVariableOffsetChoice,HistAlias,Fintype.card_fun,pow_mul]
  rw [hcard]
  rw [←mul_assoc,←mul_assoc, hS]
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  field_simp [hL] <;> ring

def actualOrdinaryAliasGaugeFine432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (u:HistAlias step.L→ℂ)(l:HistAlias step.L)(i:Fin 4):ℂ:=
  -histQ (histAliasMomentum step.L p l) i*u l

def actualOrdinaryAliasGaugeCoarse432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (u:HistAlias step.L→ℂ):ℂ:=-(∑l:HistAlias step.L,actualOrdinaryQuotientBox432 step p l*u l)

theorem actualOrdinaryAliasXGauge432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (u:HistAlias step.L→ℂ):
    actualPhysicalX0AliasMode432 step p (actualOrdinaryAliasGaugeFine432 step p u)
      (actualOrdinaryAliasGaugeCoarse432 step p u)=u:=by
  unfold actualPhysicalX0AliasMode432
  have he:actualPhysicalX0ResidueMode432 step p (actualOrdinaryAliasGaugeFine432 step p u)
      (actualOrdinaryAliasGaugeCoarse432 step p u)=
      actualPhysicalResidueSynthesis432 step.L p u:=by
    funext r
    unfold actualPhysicalX0ResidueMode432 actualOrdinaryAliasGaugeFine432 actualOrdinaryAliasGaugeCoarse432
    simp_rw [actualRectangleCenteredPairGauge432,mul_sub,sub_mul,Finset.sum_sub_distrib]
    unfold actualPhysicalResidueSynthesis432
    ring
  rw [he,actualPhysicalResidueAnalysisSynthesis432 step.L step.hL]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasXGauge432
