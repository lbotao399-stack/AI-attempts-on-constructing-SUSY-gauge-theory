import PairedWords.Enlarged

/-! The entire stencil of every strict test lies on its indicated side for sufficiently fine lattices. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {y : Site (tr.size i N)}

theorem stencil_right (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G l)
    (hp : p ∈ l) (hs : Small tr N d δ) (hv : ‖delta tr μ N‖ ≤ δ/8)
    (hy : y ∈ stencil tr i N (shiftT (delta tr μ N) p.2) d) : ¬low (μ-1) y := by
  have hx := stencil_position hd hw.2.1 hp hs hv hy
  have e := near_axis (μ := μ) hx 1 (.inl rfl) (by simpa using hw.2.2.1 p hp)
  rw [one_mul] at e
  exact (position_sign tr i N μ h y).mp ((half_pos hd).trans_le e)

theorem stencil_left (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G l)
    (D : Notes tr) (hp : p ∈ reflW D.θ μ l) (hs : Small tr N d δ) (hv : ‖delta tr μ N‖ ≤ δ/8)
    (hy : y ∈ stencil tr i N (shiftT (delta tr μ N) p.2) d) : low (μ-1) y := by
  have hx := stencil_position hd (refl_box D hw.2.1) hp hs hv hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  have e := near_axis (μ := μ) hx (-1) (.inr rfl) (by
    intro z hz
    have he := hw.2.2.1 r hr _ (reflT_supp hz)
    simpa [LatticeDag.BoundsSplit.flip_apply] using he)
  rw [neg_one_mul] at e
  by_contra hn
  have he := (position_sign tr i N μ h y).mpr hn
  change 0 < (tr.pos i N y - delta tr μ N) μ at he
  linarith

theorem fine_mesh (tr : Trajectory) (i d : ℕ) (μ : Fin 4) (hd : 0 < δ) :
    ∀ᶠ N in atTop, EvenBox (tr.size i N) ∧ Small tr N d δ ∧ ‖delta tr μ N‖ ≤ δ/8 := by
  exact (boxes tr i).and ((eventually_small tr d hd).and
    ((delta_limit tr μ).norm.eventually (ge_mem_nhds (by simp; positivity))))

#print axioms PairedWords.stencil_right
#print axioms PairedWords.stencil_left
#print axioms PairedWords.fine_mesh

end PairedWords
end
