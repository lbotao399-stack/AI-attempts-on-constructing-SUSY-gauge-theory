import RestoredSlots

/-!
# Endpoint registration for the linear and quadratic rows at any history depth
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

theorem BlockRows.advance_restored {Q : Type} [Fintype Q] (d : BlockRows m n k Q)
    (r : GraphPart m k) (u : LinkPart n k) :
    (d.attach.advance r u.attach).restored := by
  intro i j l
  rcases l with ⟨⟨y,l⟩,q⟩ | ⟨⟨x,y⟩,l,q⟩
  · exact ⟨(y,fun b => .inl ((u.jets i (resetColor j y) l).mark b,q b)),rfl⟩
  refine ⟨(y.2.1,fun b => slotKey (d.output i ((r.terms x y l).mark b) (q b))),?_⟩
  have h : (fun b => slotAt i.1 (slotKey (d.output i ((r.terms x y l).mark b) (q b)))) =
      (fun b => (d.output i ((r.terms x y l).mark b) (q b)).atRoot i.1) :=
    funext fun b => slotKey_exact _ _
  unfold rowAt
  dsimp only
  rw [h]
  rfl

def FineRows.restored (p : FineRows n) := p.first.restored ∧ p.second.restored

theorem HistoryBlock.act_restored (d : HistoryBlock m n) (p : FineRows m) :
    (d.withColor.act p).restored :=
  ⟨d.first.advance_restored p.first d.linear,
    d.second.advance_restored p.second (d.quadratic p.first (d.withColor.coarse p.first))⟩

theorem PrimaryHistory.restored (t : PrimaryHistory) (L i : ℕ) (h : i ≤ t.depth) :
    ((t.build L).atLevel i).restored := by
  cases i with
  | zero => exact ⟨GraphPart.start_restored _ _,GraphPart.start_restored _ _⟩
  | succ i =>
    rw [(t.build L).next (show i < (t.build L).depth from h)]
    exact ((t.data i h).finish L).act_restored _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.BlockRows.advance_restored
#print axioms XuGap.MagneticGrid.HistoryBlock.act_restored
#print axioms XuGap.MagneticGrid.PrimaryHistory.restored
