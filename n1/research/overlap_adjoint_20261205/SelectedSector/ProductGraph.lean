import SelectedSector.CutPreserving

/-! Equality of closures of operator products and anticommutators
on their natural domains. No claim that an unclosed product itself
has maximal domain. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A B : CoreField S.resolution.smooth}

def orderedGraph (A B : CoreField S.resolution.smooth) (x z : H) : Prop :=
  ∃ y, (B.closure S.resolution.dense).Rel x y ∧ (A.closure S.resolution.dense).Rel y z

def bracketGraph (A B : CoreField S.resolution.smooth) (x z : H) : Prop :=
  ∃ p q, orderedGraph A B x p ∧ orderedGraph B A x q ∧ p + q = z

def bracketCore (A B : CoreField S.resolution.smooth) :=
  (A.product B).plus (B.product A)

theorem graph_sandwich (A : CoreField S.resolution.smooth) (P : H → H → Prop)
    (hl : ∀ v : S.resolution.smooth, P v (A.act v))
    (hu : ∀ x y, P x y → (A.closure S.resolution.dense).Rel x y) :
    closure {w : GraphSpace H | P w.fst w.snd} = (A.relation : Set (GraphSpace H)) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun w hw => hu w.fst w.snd hw) (A.closure S.resolution.dense).closed
  change closure (↑(LinearMap.range A.embed) : Set (GraphSpace H)) ⊆ _
  apply closure_mono
  rintro _ ⟨v,rfl⟩
  exact hl v

theorem CutPreserving.orderedClosure (h : CutPreserving r A) (k : CutPreserving r B) :
    closure {w : GraphSpace H | orderedGraph A B w.fst w.snd} =
      ((A.product B).relation : Set (GraphSpace H)) := by
  apply graph_sandwich (A.product B) (orderedGraph A B)
  · exact fun v => ⟨_,B.closure_act _ v,A.closure_act _ (B.act v)⟩
  exact fun _ _ ⟨_,hb,ha⟩ => h.compose k hb ha

theorem CutPreserving.bracket (h : CutPreserving r A) (k : CutPreserving r B) :
    CutPreserving r (bracketCore A B) :=
  CutPreserving.plus (h.product k) (k.product h)

theorem CutPreserving.bracketClosure (h : CutPreserving r A) (k : CutPreserving r B) :
    closure {w : GraphSpace H | bracketGraph A B w.fst w.snd} =
      ((bracketCore A B).relation : Set (GraphSpace H)) := by
  apply graph_sandwich (bracketCore A B) (bracketGraph A B)
  · exact fun v => ⟨_,_,⟨_,B.closure_act _ v,A.closure_act _ (B.act v)⟩,
      ⟨_,A.closure_act _ v,B.closure_act _ (A.act v)⟩,rfl⟩
  rintro x _ ⟨p,q,⟨_,hb,ha⟩,⟨_,ha',hb'⟩,rfl⟩
  exact CutPreserving.add (h.product k) (k.product h) (h.compose k hb ha) (k.compose h ha' hb')

theorem CutPreserving.bracketGraph_iff (h : CutPreserving r A) (k : CutPreserving r B)
    (x z : H) :
    graphPair x z ∈ closure {w : GraphSpace H | bracketGraph A B w.fst w.snd} ↔
      ∀ {e : ℝ} (he : 0 ≤ e),
        (A.act * B.act + B.act * A.act) (r.core he x) = r.core he z := by
  rw [h.bracketClosure k]
  exact CutPreserving.maximal (h.bracket k) x z

#print axioms XuGap.SelectedSector.orderedGraph
#print axioms XuGap.SelectedSector.bracketGraph
#print axioms XuGap.SelectedSector.bracketCore
#print axioms XuGap.SelectedSector.graph_sandwich
#print axioms XuGap.SelectedSector.CutPreserving.orderedClosure
#print axioms XuGap.SelectedSector.CutPreserving.bracket
#print axioms XuGap.SelectedSector.CutPreserving.bracketClosure
#print axioms XuGap.SelectedSector.CutPreserving.bracketGraph_iff
end XuGap.SelectedSector
