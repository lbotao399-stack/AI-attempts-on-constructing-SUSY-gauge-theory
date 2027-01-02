import SelectedSector.Dotted
import SelectedSector.Words

/-! Compute a label variation on a literal compact word, replacing
one letter at a time and leaving all test functions in their slots. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H W K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup W] [Module ℂ W]
    {S : JointSpectrum H} {T : JointSpectrum K}
    {F : ContinuumFields S.resolution (Bool × W)}
    {G : ContinuumFields T.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W}

def descendant (G : ContinuumFields T.resolution (Bool × W))
    (q : Module.End ℂ W) : List (ActualGroundAtom F) → T.resolution.smooth
  | [] => 0
  | a :: l => (G.smear (!a.i.1,q a.i.2) a.f).act (G.word (words G l)) +
        actualRNFieldParityScalar a.i.1 • (G.smear a.i a.f).act (descendant G q l)

theorem descendant_eq (P : Module.End ℂ T.resolution.smooth) (q : Module.End ℂ W)
    (hΩ : P G.vacuum = 0)
    (hq : ∀ i : Bool × W, ∀ f : SpaceTest, HasCompactSupport (⇑f : Momentum → ℂ) →
      gradedDiff P (G.smear i f).act i.1 = (G.smear (!i.1,q i.2) f).act)
    (l : List (ActualGroundAtom F)) :
    P (G.word (words G l)) = descendant G q l := by
  induction l with
  | nil => exact hΩ
  | cons a l ih =>
    change P ((G.smear a.i a.f).act (G.word (words G l))) = _
    rw [graded_pass (hq a.i a.f a.compact),ih,descendant]

variable {L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector T L (Bool × W)) (B : Tags Z.fields Q bar)

include B in
theorem descendant_charges (j : Fin 2) (l : List (ActualGroundAtom F)) :
    Z.fields.susy.Q j (Z.fields.word (words Z.fields l)) = descendant Z.fields (Q j) l ∧
    Z.fields.susy.bar j (Z.fields.word (words Z.fields l)) = descendant Z.fields (bar j) l := by
  constructor
  · refine descendant_eq _ _ (Z.vacuum_susy j).1 ?_ _
    rintro ⟨p,w⟩ f hf
    simpa only [B.parity,B.hq] using B.K.qIdentity j (p,w) f hf
  refine descendant_eq _ _ (Z.vacuum_susy j).2 ?_ _
  rintro ⟨p,w⟩ f hf
  simpa only [B.parity,B.hb] using B.K.barIdentity j (p,w) f hf

include B in
theorem spin_descendant (u : WeylPair) (l : List (ActualGroundAtom F)) :
    Z.coreQ u (Z.fields.word (words Z.fields l)) =
      spinEval u (fun j => descendant Z.fields (Q j) l) ∧
    Z.coreBar u (Z.fields.word (words Z.fields l)) =
      spinEval (conj u) (fun j => descendant Z.fields (bar j) l) := by
  simp only [ContinuumSector.coreQ,ContinuumSector.coreBar,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,(descendant_charges Z B _ l).1,
    (descendant_charges Z B _ l).2,and_self]

#print axioms XuGap.SelectedSector.descendant
#print axioms XuGap.SelectedSector.descendant_eq
#print axioms XuGap.SelectedSector.descendant_charges
#print axioms XuGap.SelectedSector.spin_descendant
end XuGap.SelectedSector
