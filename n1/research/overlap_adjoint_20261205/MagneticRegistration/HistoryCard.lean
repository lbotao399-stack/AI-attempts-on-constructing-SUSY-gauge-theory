import HistorySupport

/-!
# Exact count of ordered labels and the size of a collected row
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

def slotCount (n : ℕ) := 12*n^4*(136*(1+n)^2) + 60*n^4

theorem slot_total (n : ℕ) [NeZero n] : Fintype.card (restoredSlot n) = slotCount n := by
  have ht : Fintype.card Step = 8 := by decide
  have hw : Fintype.card squareAxes = 12 := by decide
  simp only [restoredSlot,Fintype.card_prod,Fintype.card_sum,ht,hw,
    historyLink,historyLabel,Site,Fintype.card_fun,ZMod.card,Fintype.card_fin,slotCount]
  ring

theorem pair_total (n : ℕ) [NeZero n] :
    Fintype.card (restoredPair n) = 3*(slotCount n+(slotCount n)^2) := by
  unfold restoredPair restoredOrder
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fun,slot_total]
  simp only [Fintype.card_fin]
  ring

variable {σ : HistoryScale} {t : PrimaryHistory}

theorem PrimaryHistory.path_count (e : t.applies σ) (b : t.side t.depth = n)
    (i j : FullIndex n) :
    (RootedExpansion.paths (t.finite e b) i j).card ≤ 3*(slotCount n+(slotCount n)^2) := by
  classical
  apply le_trans (b:=(Finset.univ.image (restoredPattern i j)).card)
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨u,rfl⟩ := t.support e b i j (((t.finite e b) i j).mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  exact Finset.card_image_le.trans_eq (Finset.card_univ.trans (pair_total _))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slot_total
#print axioms XuGap.MagneticGrid.pair_total
#print axioms XuGap.MagneticGrid.PrimaryHistory.path_count
