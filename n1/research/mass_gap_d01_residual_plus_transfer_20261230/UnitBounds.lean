import MassLift.UnitControl

/-! The pointwise part of the chessboard bound already suffices for space-separated tuples. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

theorem unit_bounds {tr : Trajectory} {R : Renormalization tr} {D : Notes tr}
    {z : ℕ → ℕ → Label → Test → ℂ} (h : BoundsSplit.Leaves R z D) :
    UnitControl R D.G := by
  classical
  intro k V hV ρ ε hε
  choose 𝓦 h1 h2 h3 using fun j => h.conventions.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have h𝓥 : ∀ j, V j ∈ 𝓥 := fun j =>
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  obtain ⟨C,r,hC,hw⟩ := word_bounds h.grid h.conventions h.translation h.reflection
    h.filled h.mass 𝓥
    (fun W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact h2 j W hj)
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) k ρ ε hε
  refine ⟨𝓥,C * (1 + C)^k,r,h𝓥,?_⟩
  filter_upwards [hw] with i hi g hg
  have b : ∀ᶠ N in atTop, ∀ w ∈ (BoundsSplit.word V g).sublists.toFinset,
      ‖wordVal R z i N w‖ ≤ C :=
    (Finset.eventually_all _).2 fun w hw =>
      hi.1 w (hg.sublist (List.mem_sublists.1 (List.mem_toFinset.1 hw)))
  filter_upwards [b] with N hN
  exact corr_le R z i N V g hC fun w hw =>
    hN w (List.mem_toFinset.2 (List.mem_sublists.2 hw))

#print axioms MassLift.unit_bounds

end MassLift
end
