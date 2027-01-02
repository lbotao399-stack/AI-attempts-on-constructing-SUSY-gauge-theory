import SelectedSector.GridCore
import SelectedSector.Descendant
import SelectedSector.Selection

/-! A countable graph prescription using just the original shifted
compact words. Only word values and their prescribed outputs enter
the spanning pairs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H W K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {T : JointSpectrum K}
    {F : ContinuumFields S.resolution (Bool × W)}
    {G : ContinuumFields T.resolution (Bool × W)}
variable {Λ : Type} [MeasurableSpace Λ] (C : Common S F Λ)

def wordGraph (C : Common S F Λ) (G : ContinuumFields T.resolution (Bool × W))
    (d : List (ActualGroundAtom F) → T.resolution.smooth) : Submodule ℂ (GraphSpace K) :=
  (Submodule.span ℂ {z | ∃ i n j k,
    let l := (C.r i).map fun a => a.shift (jointVector (difference n j k))
    z = graphPair (value G l) (d l:K)}).topologicalClosure

theorem word_graph (e : Eligible C T G) (ht : Translates T G)
    {P : Module.End ℂ T.resolution.smooth} {r : EnergyCut P T.cut}
    {A : CoreField T.resolution.smooth} (ha : CutPreserving r A)
    (hb : CutPreserving r A.reverse)
    (hU : ∀ p, (A.closure T.resolution.dense).Stable (T.U p) (T.U p))
    (d : List (ActualGroundAtom F) → T.resolution.smooth)
    (hc : ∀ l : List (ActualGroundAtom F), A.act (G.word (words G l)) = d l) :
    wordGraph C G d = (A.closure T.resolution.dense).space := by
  let w := fun i => G.word (words G (C.r i))
  have hh (i : ℕ) (p : FourMomentum) :
      T.U p (A.act (w i)) = (d ((C.r i).map fun a => a.shift (jointVector p)):K) := by
    have hu := hU p _ _ (A.closure_act T.resolution.dense (w i))
    change (A.closure T.resolution.dense).Rel (T.U p (value G (C.r i))) _ at hu
    rw [value_translate G ht e.ground] at hu
    rw [←hc]
    exact graph_unique _ hu (A.closure_act _ _)
  rw [←grid_core (w:=w) e.dense ha hb hU]
  have hr (i : ℕ) (p : FourMomentum) :
      T.U p (w i) = value G ((C.r i).map fun a => a.shift (jointVector p)) :=
    value_translate G ht e.ground _ _
  simp only [gridPairs,wordGraph,hr,hh]

#print axioms XuGap.SelectedSector.wordGraph
#print axioms XuGap.SelectedSector.word_graph
end XuGap.SelectedSector
