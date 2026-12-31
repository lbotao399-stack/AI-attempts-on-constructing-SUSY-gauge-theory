import ActualOrdinaryPhysicalX0MeanMultiplicity432

/-! Actual weighted sample-mean X0 column count. Coarse root,
true lifted edge, complete endpoint pair, actual central x and
ordered sample tuple are distinct labels of one physical term.
No independent deduplicated sample or Bell partition. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}

def actualStationarySampleMember432 (step:ActualOrdinaryHistoryStep)
    (d:ActualFirstVariableOffsetChoice step.L step.J):ActualOrdinaryStationaryRectangle432 step:=
  actualOrdinaryStationaryRectangleMember432 step (actualFirstVariableOffset step.L step.J d)
    (actualOrdinaryStationarySampleOffsetBound432 step d)

theorem actualStationarySampleMemberLift432 (step:ActualOrdinaryHistoryStep)
    (d:ActualFirstVariableOffsetChoice step.L step.J):
    actualOrdinaryStationaryRectangleLift432 step (actualStationarySampleMember432 step d)=
      actualFirstVariableOffset step.L step.J d:=
  actualOrdinaryStationaryRectangleMemberLift432 step _ _

theorem actualRectangleDataSampleMember432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(σ:Paper.Lattice M→FrameOrder)
    (y:Paper.Lattice M)(d:ActualFirstVariableOffsetChoice step.L step.J):
    actualOrdinaryJointSample432 step
      (actualOrdinaryStationaryRectangleData432 step hNM cutC σ) y d=
      actualStationarySampleMember432 step d:=by
  apply actualOrdinaryStationaryRectangleLiftInjective432 step
  rw [actualStationarySampleMemberLift432]
  exact actualOrdinaryBondRosterFromLifts_left step.L step.J 0
    (actualOrdinaryStationaryRectangleRoot432 step) (actualOrdinaryStationaryRectangleRoot432 step)
    (actualOrdinaryStationaryRectangleLift432 step) (actualOrdinaryStationaryRectangleLift432 step)
    (actualOrdinaryStationaryRectangleSamples432 step) (actualOrdinaryStationaryRectangleSamples432 step) d

abbrev ActualX0MeanPath432 (step:ActualOrdinaryHistoryStep)(i:Fin 4):Type:=
  Σ x:Paper.Lattice N,Σ d:ActualFirstVariableOffsetChoice step.L step.J,
    Σ b:ActualOrdinaryStationaryRectangle432 step,Σ π:FrameOrder,
    ActualRectAxisOccurrence432 (ActualStationarySide432 step) (actualStationarySampleMember432 step d) b i

def actualX0MeanStoredEdge432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)
    (q:ActualX0MeanPath432 (N:=N) step i):ActualOrdinaryStationaryRectangle432 step:=
  actualRectAxisStoredEdge432 (ActualStationarySide432 step) q.2.2.2.1
    (actualStationarySampleMember432 step q.2.1) q.2.2.1 i q.2.2.2.2

def actualX0MeanStoredPhysicalPoint432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)
    (q:ActualX0MeanPath432 (N:=N) step i):Paper.Lattice N:=
  actualOrdinaryPeriodicLift
    (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=M) step q.1))
    (actualOrdinaryStationaryRectangleLift432 step (actualX0MeanStoredEdge432 step i q))

abbrev ActualX0MeanPathHit432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)(e:Paper.Lattice N):Type:=
  {q:ActualX0MeanPath432 (N:=N) step i//
    actualX0MeanStoredPhysicalPoint432 (M:=M) step i q=e}

instance (step:ActualOrdinaryHistoryStep)(i:Fin 4)(e:Paper.Lattice N):
    Fintype (ActualX0MeanPathHit432 (M:=M) step i e):=Fintype.ofFinite _

abbrev ActualX0MeanColumnBoundCarrier432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)(e:Paper.Lattice N):Type:=
  Σ π:FrameOrder,Σ yr:ActualPhysicalRectangleRootFiber432 (M:=M) step e,
    Σ abk:ActualRectStoredEdgeHit432 (ActualStationarySide432 step) π i yr.val.2,
      ActualCentralPhysicalFiber432 (N:=N) step yr.val.1×
      ActualStationarySampleLiftFiber432 step.L step.J
        (actualOrdinaryStationaryRectangleLift432 step abk.val.1.1)

def actualX0MeanPathHitEmbedding432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)(e:Paper.Lattice N):
    ActualX0MeanPathHit432 (M:=M) step i e↪ActualX0MeanColumnBoundCarrier432 (M:=M) step i e where
  toFun q:=
    ⟨q.val.2.2.2.1,
      ⟨⟨(actualOrdinaryJointParent432 (M:=M) step q.val.1,
          actualX0MeanStoredEdge432 step i q.val),q.property⟩,
        ⟨⟨⟨(actualStationarySampleMember432 step q.val.2.1,q.val.2.2.1),q.val.2.2.2.2⟩,rfl⟩,
          (⟨q.val.1,rfl⟩,⟨q.val.2.1,(actualStationarySampleMemberLift432 step q.val.2.1).symm⟩)⟩⟩⟩
  inj':=by
    intro q q' he
    -- Recover the ordinary finite labels x,d,b,π directly; then the
    -- actual stored edge occurrence key in the dependent fibre.
    rcases q with ⟨⟨x,d,b,π,k⟩,hq⟩
    rcases q' with ⟨⟨x',d',b',π',k'⟩,hq'⟩
    have hπ:π=π':=congrArg Sigma.fst he
    subst π'
    have htail:=eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
    have hPair:=eq_of_heq ((Sigma.mk.inj_iff.mp htail).2)
    have hAB:=congrArg Sigma.fst hPair
    have hbd:=congrArg (fun t=>t.val.1.2) hAB
    have hRest:=eq_of_heq ((Sigma.mk.inj_iff.mp hPair).2)
    have hx:=congrArg (fun t=>t.1.val) hRest
    have hd:=congrArg (fun t=>t.2.val) hRest
    subst x';subst d';subst b'
    have hk:=congrArg (fun t=>t.val.2) hAB
    subst k'
    rfl

theorem actualX0MeanPathColumnCount432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(i:Fin 4)(e:Paper.Lattice N):
    Fintype.card (ActualX0MeanPathHit432 (M:=M) step i e)≤
      24*((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4*
        (ActualStationarySide432 step)^5*(step.L^4*step.L^(4*(step.J-1))):=by
  have h0:=Fintype.card_le_of_injective (actualX0MeanPathHitEmbedding432 step i e)
    (actualX0MeanPathHitEmbedding432 step i e).injective
  apply h0.trans
  let n:=ActualStationarySide432 step
  let C:=((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4
  let D:=step.L^4*step.L^(4*(step.J-1))
  rw [Fintype.card_sigma]
  calc
    _≤∑π:FrameOrder,Fintype.card (ActualPhysicalRectangleRootFiber432 (M:=M) step e)*n^5*D:=by
      apply Finset.sum_le_sum
      intro π _
      rw [Fintype.card_sigma]
      trans ∑yr:ActualPhysicalRectangleRootFiber432 (M:=M) step e,n^5*D
      · apply Finset.sum_le_sum
        intro yr _
        rw [Fintype.card_sigma]
        trans Fintype.card (ActualRectStoredEdgeHit432 n π i yr.val.2)*D
        · simp only [←Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod]
          apply Finset.sum_le_sum
          intro abk _
          rw [actualCentralPhysicalFiberCount432 step hNM]
          exact Nat.mul_le_mul_left _ (actualStationarySampleLiftFiberCount432 step.L step.J step.hL hJ _)
        · exact Nat.mul_le_mul_right _ (actualRectStoredEdgeHitCount432 n π i yr.val.2)
      · simp [nsmul_eq_mul,mul_assoc]
    _≤_:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hπ:Fintype.card FrameOrder=24:=by decide
      rw [hπ]
      exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right (n^5)
        (Nat.mul_le_mul_left 24 (actualPhysicalRectangleRootIncidence432 step hNM e)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0MeanPathColumnCount432
