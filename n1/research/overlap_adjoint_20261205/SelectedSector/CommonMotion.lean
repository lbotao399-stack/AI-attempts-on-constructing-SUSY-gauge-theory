import SelectedSector.Common
import XuGap.ActualCommonGraphGradeFull
import XuGap.ActualPrimaryBareFiber
import XuGap.ActualTranslationGeneratorFromDerivative
import XuGap.ActualPresectorPointCovariance

/-! Commutation of the physical grading and of the common graph
projections is determined on the same dense compact words. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
    (C : Common S F Λ)

theorem Common.on_words (A B : H →L[ℂ] H)
    (h : ∀ i, A (value F (C.r i)) = B (value F (C.r i))) : A = B := by
  have hs : Submodule.span ℂ (range (fun i => value F (C.r i))) ≤
      LinearMap.ker (A - B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (h i)
  exact ContinuousLinearMap.ext (congrFun (Continuous.ext_on C.dense A.continuous B.continuous
    (fun _ hv => sub_eq_zero.mp (hs hv))))

theorem word_parity (l : List (ActualGroundAtom F)) :
    F.grade.sign (value F l) = if actualGroundWordParity l then -value F l else value F l := by
  have idF : atom (F:=F) F = id := funext fun _ => rfl
  rw [value_act,idF,List.map_id]
  exact actualGroundAtomWord_grade l F.vacuum F.evenVacuum

theorem shift_parity (x : Momentum) (l : List (ActualGroundAtom F)) :
    actualGroundWordParity (l.map fun a => a.shift x) = actualGroundWordParity l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,actualGroundWordParity,actualGroundWordParity,ih]
    rfl

include C in
theorem Common.grade (x : FourMomentum) : Commute F.grade.sign (S.U x) := by
  apply C.on_words
  intro i
  simp only [ContinuousLinearMap.mul_apply,word_parity,value_translate F C.move C.ground,
    shift_parity]
  split <;> simp only [map_neg,value_translate F C.move C.ground]

theorem Common.central_grade (A : Set Λ) (hA : MeasurableSet A) :
    Commute (C.p A) F.grade.sign :=
  actualCommonGraph_gradeFull C.total C.ground C.move _ (C.P.graph A hA) C.grade

variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {G : ContinuumFields S.resolution (Bool × W)} (D : Common S G Λ)
    {P : ActualOriginalPoincareFiber (L:=L) S} {a : L →* Module.End ℂ W} {z : L}
    (h : ActualPrimaryBareFiber G P a z)

include h in
theorem common_generators (j : Fin 4) : IsTranslationGenerator S j (G.susy.P j) :=
  actualTranslationGenerator_of_derivative S j _ (h.generator j)

include h in
theorem Common.lorentz (g : L) (fix : ∀ v : H, S.cut 0 v = v → P.W g v = v)
    (A : Set Λ) (hA : MeasurableSet A) :
    Commute (D.p A) (P.W g : H →L[ℂ] H) := by
  have ha : ∀ u : ActualGroundAtom G, ∃ q : List (ActualGroundAtom G) →₀ ℂ,
      ∀ v : S.resolution.smooth, P.action.transform g (u.field.val.act v) =
        q.sum (fun l c => c • actualGroundAtomAct l (P.action.transform g v)) := by
    intro u
    let t : ActualGroundAtom G := ⟨(u.i.1,a g u.i.2),actualShapePush (P.P g) u.f,
      actualPresectorShapePush_compact P.action g u.f u.compact⟩
    refine ⟨Finsupp.single [t] 1,fun v => ?_⟩
    rw [Finsupp.sum_single_index (by simp),one_smul]
    exact h.transformAtom g u.i u.f u.compact v
  apply D.on_words
  intro i
  have hp : (S.input 0).includeBand G.vacuum = G.vacuum := Subtype.ext D.ground
  have ht : value G (D.r i) = actualGroundAtomColumn ((D.r i).map (atom G)) G.vacuum := by
    rw [value_act,actualGroundAtomColumn_apply,hp]
  obtain ⟨q,hq⟩ := actualCommonLorentz_column P.action g ha fix ((D.r i).map (atom G))
  change D.p A ((P.action.motion g).W (value G (D.r i))) =
    (P.action.motion g).W (D.p A (value G (D.r i)))
  rw [ht,hq _ D.ground,actualCommonGraph_eval D.total D.ground D.move _ (D.P.graph A hA),
    actualCommonGraph_atomColumn D.total D.ground D.move _ (D.P.graph A hA),hq _ (D.fixed A hA)]

#print axioms XuGap.SelectedSector.Common.on_words
#print axioms XuGap.SelectedSector.word_parity
#print axioms XuGap.SelectedSector.shift_parity
#print axioms XuGap.SelectedSector.Common.grade
#print axioms XuGap.SelectedSector.Common.central_grade
#print axioms XuGap.SelectedSector.common_generators
#print axioms XuGap.SelectedSector.Common.lorentz
end XuGap.SelectedSector
