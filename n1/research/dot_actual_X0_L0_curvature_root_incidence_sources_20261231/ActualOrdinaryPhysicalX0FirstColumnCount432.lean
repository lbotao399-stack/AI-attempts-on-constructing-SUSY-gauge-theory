import ActualOrdinaryPhysicalPairOccurrencePolynomial432

/-! Concrete actual first X0 pair-response column count over
all physical central fine sites, endpoints and 24 orders.
The injection preserves every true lifted target occurrence
and uses the physical root fraction fibre, not global volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}

abbrev ActualStationarySide432 (step:ActualOrdinaryHistoryStep):ℕ:=
  2*actualOrdinaryStationaryPatchRadius432 step+1

theorem actualCentralMemberPhysicalPoint432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:Paper.Lattice N):
    actualOrdinaryPeriodicLift
      (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=M) step x))
      (actualOrdinaryStationaryRectangleLift432 step
        (actualOrdinaryStationaryRectangleCentralMember432 step x))=x:=by
  unfold actualOrdinaryStationaryRectangleCentralMember432
  rw [actualOrdinaryStationaryRectangleMemberLift432]
  funext i
  have he:=actualA0PhysicalCenteredCoord432 step hNM x i
  have h:actualOrdinaryJointParent432 (M:=M) step x=actualOrdinaryScalarParent (M:=M) step.L x:=rfl
  rw [h]
  unfold actualOrdinaryPeriodicLift actualSmoothRoot
  have hcast:=congrArg (fun t:ℤ=>(t:ZMod N.val)) he
  push_cast at hcast ⊢
  rw [ZMod.natCast_zmod_val] at hcast
  linear_combination -hcast

abbrev ActualX0FirstPath432 (step:ActualOrdinaryHistoryStep)(i:Fin 4):Type:=
  Σ x:Paper.Lattice N,Σ b:ActualOrdinaryStationaryRectangle432 step,Σ π:FrameOrder,
    ActualRectAxisOccurrence432 (ActualStationarySide432 step)
      (actualOrdinaryStationaryRectangleCentralMember432 step x) b i

def actualX0FirstStoredEdge432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)
    (q:ActualX0FirstPath432 (N:=N) step i):ActualOrdinaryStationaryRectangle432 step:=
  actualRectAxisStoredEdge432 (ActualStationarySide432 step) q.2.2.1
    (actualOrdinaryStationaryRectangleCentralMember432 step q.1) q.2.1 i q.2.2.2

def actualX0FirstStoredPhysicalPoint432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)
    (q:ActualX0FirstPath432 (N:=N) step i):Paper.Lattice N:=
  actualOrdinaryPeriodicLift
    (actualSmoothRoot step.L (actualOrdinaryJointParent432 (M:=M) step q.1))
    (actualOrdinaryStationaryRectangleLift432 step (actualX0FirstStoredEdge432 step i q))

abbrev ActualX0FirstPathHit432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)(e:Paper.Lattice N):Type:=
  {q:ActualX0FirstPath432 (N:=N) step i//
    actualX0FirstStoredPhysicalPoint432 (M:=M) step i q=e}

instance (step:ActualOrdinaryHistoryStep)(i:Fin 4)(e:Paper.Lattice N):
    Fintype (ActualX0FirstPathHit432 (M:=M) step i e):=Fintype.ofFinite _

abbrev ActualX0FirstColumnBoundCarrier432 (step:ActualOrdinaryHistoryStep)
    (i:Fin 4)(e:Paper.Lattice N):Type:=
  Σ π:FrameOrder,Σ yr:ActualPhysicalRectangleRootFiber432 (M:=M) step e,
    ActualRectStoredEdgeHit432 (ActualStationarySide432 step) π i yr.val.2

def actualX0FirstPathHitEmbedding432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(i:Fin 4)(e:Paper.Lattice N):
    ActualX0FirstPathHit432 (M:=M) step i e↪ActualX0FirstColumnBoundCarrier432 (M:=M) step i e where
  toFun q:=
    ⟨q.val.2.2.1,
      ⟨⟨(actualOrdinaryJointParent432 (M:=M) step q.val.1,
          actualX0FirstStoredEdge432 step i q.val),q.property⟩,
        ⟨⟨(actualOrdinaryStationaryRectangleCentralMember432 step q.val.1,q.val.2.1),q.val.2.2.2⟩,rfl⟩⟩⟩
  inj' :=by
    intro q q' he
    rcases q with ⟨⟨x,b,π,k⟩,hq⟩
    rcases q' with ⟨⟨x',b',π',k'⟩,hq'⟩
    -- Decode the common actual order and root fibre.
    have hπ:π=π':=congrArg Sigma.fst he
    subst π'
    have htail:=Sigma.mk.inj_iff.mp he |>.2
    have hy:actualOrdinaryJointParent432 (M:=M) step x=
        actualOrdinaryJointParent432 (M:=M) step x':=congrArg (fun z=>z.1.val.1) (eq_of_heq htail)
    have htail':=Sigma.mk.inj_iff.mp (eq_of_heq htail) |>.2
    have hab:(actualOrdinaryStationaryRectangleCentralMember432 step x,b)=
        (actualOrdinaryStationaryRectangleCentralMember432 step x',b'):=by
      exact congrArg (fun z=>z.val.1) (eq_of_heq htail')
    have hx:x=x':=by
      rw [←actualCentralMemberPhysicalPoint432 step hNM x,
        ←actualCentralMemberPhysicalPoint432 step hNM x',hy,congrArg Prod.fst hab]
    have hb:b=b':=congrArg Prod.snd hab
    subst x';subst b'
    have hk:k=k':=by exact congrArg (fun z=>z.val.2) (eq_of_heq htail')
    subst k'
    rfl

theorem actualX0FirstPathColumnCount432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(i:Fin 4)(e:Paper.Lattice N):
    Fintype.card (ActualX0FirstPathHit432 (M:=M) step i e)≤
      24*((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4*
        (ActualStationarySide432 step)^5:=by
  have h0:=Fintype.card_le_of_injective (actualX0FirstPathHitEmbedding432 step hNM i e)
    (actualX0FirstPathHitEmbedding432 step hNM i e).injective
  apply h0.trans
  rw [Fintype.card_sigma]
  calc
    _≤∑π:FrameOrder,
        Fintype.card (ActualPhysicalRectangleRootFiber432 (M:=M) step e)*
          (ActualStationarySide432 step)^5:=by
      apply Finset.sum_le_sum
      intro π _
      rw [Fintype.card_sigma]
      simp only [←Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      apply Finset.sum_le_sum
      intro yr _
      exact actualRectStoredEdgeHitCount432 _ π i yr.val.2
    _≤_:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hπ:Fintype.card FrameOrder=24:=by decide
      rw [hπ]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (actualPhysicalRectangleRootIncidence432 step hNM e))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0FirstPathColumnCount432
