import ActualHistoryExteriorMatrixContract432

/-! Matrix reading of the actual four-axis double lift: literal
HistFace 2/3 sorted finite subsets, true D/D^sharp; no independent
matrix lift or altered sign convention. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

private theorem actualHistBianchiSubsetCases432 (I:Finset (Fin 4)):
    I=∅ ∨ I={0} ∨ I={1} ∨ I={2} ∨ I={3} ∨
    I={0,1} ∨ I={0,2} ∨ I={0,3} ∨ I={1,2} ∨ I={1,3} ∨ I={2,3} ∨
    I={0,1,2} ∨ I={0,1,3} ∨ I={0,2,3} ∨ I={1,2,3} ∨ I={0,1,2,3}:=by
  revert I
  decide

/-- Each degree 1 × degree 2 entry of target contraction is exactly
the corresponding literal D1 sharp times F. -/
theorem actualHistEmbedTargetContract432 (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (p:HistMomentum)(i:Fin 4)(J:HistFace 2):
    histContractTarget (-1) (histEmbedTwoFormMatrix F) p {i} J.val=
      (histD1star p * F p) i J:=by
  classical
  let K:HistFace 1:=⟨{i},by simp⟩
  change histExteriorContract (-1) 4 (fun q I=>histEmbedTwoFormMatrix F q I J.val) p K.val=_
  symm
  rw [Matrix.mul_apply]
  change (∑I:HistFace 2,histDnextStar 1 p K I*F p I J)=_
  exact actualHistExteriorMatrixContractSharp432 1 p K (fun I=>F p I J)
    (fun I=>histEmbedTwoFormMatrix F p I J.val) (fun I=>by
      simp [histEmbedTwoFormMatrix,I.property,J.property])

theorem actualHistEmbedSourceContract432 (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (p:HistMomentum)(I:HistFace 2)(j:Fin 4):
    histContractSource 1 (histEmbedTwoFormMatrix F) p I.val {j}=
      (F p * histD1 p) I j:=by
  classical
  let K:HistFace 1:=⟨{j},by simp⟩
  change histExteriorContract 1 4 (fun q J=>histEmbedTwoFormMatrix F q I.val J) p K.val=_
  symm
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (F p I _)]
  change (∑J:HistFace 2,histDnext 1 p J K*F p I J)=_
  exact actualHistExteriorMatrixContract432 1 p K (fun J=>F p I J)
    (fun J=>histEmbedTwoFormMatrix F p I.val J) (fun J=>by
      simp [histEmbedTwoFormMatrix,I.property,J.property])

theorem actualHistEmbedDegree432 (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ):
    ActualHistTensorDegree432 2 2 (histEmbedTwoFormMatrix F):=by
  intro p I J h
  rcases h with h|h <;> simp [histEmbedTwoFormMatrix,h]

theorem actualHistEmbedAnalytic432 (D:Set HistMomentum)
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (hF:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) D):
    ActualHistTensorAnalytic432 D (histEmbedTwoFormMatrix F):=by
  intro I J
  by_cases hI:I.card=2 <;> by_cases hJ:J.card=2
  · simpa only [histEmbedTwoFormMatrix,hI,hJ,dif_pos] using hF ⟨I,hI⟩ ⟨J,hJ⟩
  all_goals simp [histEmbedTwoFormMatrix,hI,hJ]; exact analyticOnNhd_const

theorem actualHistEmbedTargetClosed432 (D:Set HistMomentum)
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (h:∀p∈D,histD1star p*F p=0):
    ∀p∈D,∀I J,histContractTarget (-1) (histEmbedTwoFormMatrix F) p I J=0:=by
  intro p hp I J
  by_cases hI:I.card=1
  · by_cases hJ:J.card=2
    · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hI
      subst I
      rw [actualHistEmbedTargetContract432 F p i ⟨J,hJ⟩]
      simp [h p hp]
    · exact actualHistTensorTargetContractDegree432 (-1) 1 2 _ (actualHistEmbedDegree432 F)
        p I J (Or.inr hJ)
  · exact actualHistTensorTargetContractDegree432 (-1) 1 2 _ (actualHistEmbedDegree432 F)
      p I J (Or.inl hI)

theorem actualHistEmbedSourceClosed432 (D:Set HistMomentum)
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (h:∀p∈D,F p*histD1 p=0):
    ∀p∈D,∀I J,histContractSource 1 (histEmbedTwoFormMatrix F) p I J=0:=by
  intro p hp I J
  by_cases hJ:J.card=1
  · by_cases hI:I.card=2
    · obtain ⟨j,hj⟩:=Finset.card_eq_one.mp hJ
      subst J
      rw [actualHistEmbedSourceContract432 F p ⟨I,hI⟩ j]
      simp [h p hp]
    · exact actualHistTensorSourceContractDegree432 1 2 1 _ (actualHistEmbedDegree432 F)
        p I J (Or.inl hI)
  · exact actualHistTensorSourceContractDegree432 1 2 1 _ (actualHistEmbedDegree432 F)
      p I J (Or.inr hJ)

/-- Actual degree (3,3) double contraction detected on sorted
two-form rows. Degree support excludes every other inserted index. -/
theorem actualHistBianchiMatrixRead432 (B:HistTensorSymbol)(hB:ActualHistTensorDegree432 3 3 B)
    (p:HistMomentum)(I J:HistFace 2):
    histContractTarget (-1) (histContractSource 1 B) p I.val J.val=
      (histDnextStar 2 p * (Matrix.of (fun K L:HistFace 3=>B p K.val L.val)) * histDnext 2 p) I J:=by
  classical
  let C:Matrix (HistFace 3) (HistFace 3) ℂ:=fun K L=>B p K.val L.val
  have hsource (K:HistFace 3):
      (C*histDnext 2 p) K J=histContractSource 1 B p K.val J.val:=by
    rw [Matrix.mul_apply]
    simp_rw [mul_comm (C K _)]
    exact actualHistExteriorMatrixContract432 2 p J (fun L=>C K L)
      (fun L=>B p K.val L) (fun L=>rfl)
  rw [Matrix.mul_assoc]
  change _=(histDnextStar 2 p*(C*histDnext 2 p)) I J
  rw [Matrix.mul_apply]
  simp_rw [hsource]
  symm
  exact actualHistExteriorMatrixContractSharp432 2 p I
    (fun K=>histContractSource 1 B p K.val J.val)
    (fun K=>histContractSource 1 B p K J.val) (fun K=>rfl)

theorem actualHistDoubleBianchiMatrix432 (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (hF:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) D)
    (hl:∀p∈D,histD1star p*F p=0)(hr:∀p∈D,F p*histD1 p=0):
    (∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) D) ∧
    ∀p∈D,histDnextStar 2 p * histDoubleBianchiLift F p * histDnext 2 p=F p:=by
  obtain ⟨hd,ha,h⟩:=actualHistTensorDoubleLift432 D hDom (histEmbedTwoFormMatrix F)
    (actualHistEmbedDegree432 F) (actualHistEmbedAnalytic432 D F hF)
    (actualHistEmbedTargetClosed432 D F hl) (actualHistEmbedSourceClosed432 D F hr)
  constructor
  · intro I J
    exact ha I.val J.val
  · intro p hp
    ext I J
    have hh:=h p hp I.val J.val
    rw [actualHistBianchiMatrixRead432 _ hd] at hh
    change (histDnextStar 2 p * histDoubleBianchiLift F p * histDnext 2 p) I J = _ at hh
    simpa [histEmbedTwoFormMatrix,I.property,J.property] using hh

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistDoubleBianchiMatrix432
